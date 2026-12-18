import StrongColoring.Proof.Catalogue
import StrongColoring.Proof.Histogram

/-!
# Exhaustive coverage by extending prefixes

A prefix is safe when it cannot be followed by any list of the remaining
shape to form a balanced obstruction. For every possible next ring, either
the counts preclude balance, or a checked change of presentation carries
the extended prefix to a safe row. The palette change acts on the as yet
unseen suffix as well.
-/

namespace Proof.Packed

open Kempe

def Safe (n : ℕ) (rest : List ℕ) (u : Rings Colour) : Prop :=
  ∀ v, shape v = rest → Within n (u ++ v) → ¬Obstruction (u ++ v)

def Covered (n : ℕ) (pre rest : List ℕ) (t : Table) : Prop :=
  ∀ i, i < t.size → Safe n rest (unpack pre (t.get i))

theorem clear_covered {n : ℕ} {s : List ℕ} {t : Table} (h : Clear s t) :
    Covered n s [] t := by
  intro i hi v hv _
  have e : v = [] := List.map_eq_nil_iff.mp hv
  rw [e,List.append_nil]
  exact h _ hi

def start : Table := ⟨1,fun _ => 0⟩

theorem covered_wins {s : List ℕ} (h : Covered s.sum [] s start) : Wins s := by
  intro w he hw
  exact h 0 (by decide) w he hw

theorem Safe.recode {n : ℕ} {rest : List ℕ} {u v : Rings Colour} (h : Safe n rest v)
    (e : Recode u v) : Safe n rest u := by
  intro t ht hb ho
  exact h t ht ((e.append_right t).within hb) ((e.iff t).mp ho)

theorem Safe.palette {n : ℕ} {rest : List ℕ} {u : Rings Colour} {π : Colour → Colour}
    (h : Safe n rest (draw π u)) (hi : Function.Injective π) : Safe n rest u := by
  intro t ht hb ho
  have he : draw π (u ++ t) = draw π u ++ draw π t := List.map_append
  have hm := within_palette hb π hi
  have hn := ho.palette π hi
  rw [he] at hm hn
  exact h _ ((draw_shape _ _).trans ht) hm hn

structure Stage where
  n : ℕ
  pre : List ℕ
  k : ℕ
  rest : List ℕ
  src : Table
  dest : Table

def Stage.extended (a : Stage) := a.pre ++ [a.k]

def extension (lib : Library) (a : Stage) (i j : ℕ) : ℕ :=
  cut (2*a.pre.sum) (a.src.get i) ||| ((lib a.k).rep j <<< (2*a.pre.sum))

def link (lib : Library) (a : Stage) (i j ref : ℕ) : Bool :=
  let r := ref &&& 8191
  r < a.dest.size &&
    sameOrbit lib a.extended (a.dest.get r) (extension lib a i j) (ref >>> 13)

def possible (lib : Library) (a : Stage) (counts j : ℕ) :=
  feasible a.n a.rest.sum (counts + census a.k ((lib a.k).rep j))

def Routed (lib : Library) (a : Stage) (i : ℕ) : Prop :=
  ∀ j, j < (lib a.k).size → possible lib a (census a.pre.sum (a.src.get i)) j = true →
    ∃ ref, link lib a i j ref = true

theorem extension_eq (lib : Library) (a : Stage) (i j : ℕ) :
    unpack a.extended (extension lib a i j) =
      unpack a.pre (a.src.get i) ++ [digits a.k ((lib a.k).rep j)] := by
  rw [extension, Stage.extended, unpack_join]
  rfl

theorem link_safe {a : Stage} {lib : Library} (hl : Sound lib a.extended)
    (hn : a.extended.sum ≤ 20) (h : Covered a.n a.extended a.rest a.dest)
    {i j ref : ℕ} (he : link lib a i j ref = true) :
    Safe a.n a.rest (unpack a.pre (a.src.get i) ++ [digits a.k ((lib a.k).rep j)]) := by
  rw [← extension_eq]
  rw [link, Bool.and_eq_true, decide_eq_true_eq] at he
  have hp := he.2
  rw [sameOrbit, Bool.and_eq_true] at hp
  have hr := sameOrbit_sound hl hn he.2
  exact ((h _ he.1).recode hr.symm).palette (palette_injective hp.1)

theorem advance {a : Stage} {lib : Library} (hl : Sound lib a.extended)
    (hn : a.extended.sum ≤ 20) (route : Interval (Routed lib a) 0 a.src.size)
    (h : Covered a.n a.extended a.rest a.dest) :
    Covered a.n a.pre (a.k :: a.rest) a.src := by
  intro i hi t ht hb ho
  cases t with
  | nil => simp [shape] at ht
  | cons u v =>
    obtain ⟨hu,hv⟩ := List.cons.inj ht
    change u.length = a.k at hu
    change shape v = a.rest at hv
    have hk := hl a.k (by simp [Stage.extended])
    let w := pack u
    have hw : w < 2^(2*a.k) := by rw [← hu]; exact pack_lt _
    let j := (lib a.k).index w
    have hr := hk.same _ hw
    have eu : digits a.k w = u := by rw [← hu]; exact unpack_digits u
    rw [eu] at hr
    let U := unpack a.pre (a.src.get i)
    let V := digits a.k ((lib a.k).rep j)
    have recode : Recode (U ++ u::v) ((U ++ [V]) ++ v) := by
      rw [List.append_assoc]
      exact (hr.append_right v).append_left U
    have hb' := recode.within hb
    have ho' := recode.whole.mp ho
    have len : (U ++ [V]).flatten.length ≤ 20 := by
      rw [List.length_flatten]
      change (shape (U ++ [V])).sum ≤ 20
      rw [show shape (U ++ [V]) = a.extended from
        (congrArg shape (extension_eq lib a i j)).symm.trans (unpack_shape _ _)]
      exact hn
    have feas := feasible_of_within hb' len
    have feasible' : possible lib a (census a.pre.sum (a.src.get i)) j = true := by
      rw [possible,census_spec,census_spec]
      have len' : v.flatten.length = a.rest.sum := by rw [List.length_flatten, ← hv]; rfl
      rw [List.flatten_append, fourCounts_append, len', List.flatten_cons,
        List.flatten_nil, List.append_nil] at feas
      unfold U at feas
      rw [unpack_flatten] at feas
      exact feas
    obtain ⟨ref,hlink⟩ := route i (Nat.zero_le _) hi j (hk.bound w hw) feasible'
    exact link_safe hl hn h hlink v hv hb' ho'

end Proof.Packed
