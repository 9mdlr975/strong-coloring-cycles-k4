import StrongColoring.Proof.Boundary
import Mathlib.Data.List.FinRange

/-!
# The finite boundary game implies edge-colourability

Positions are indexed in the order in which the terminals occur in the
lists. A hypothetical obstruction yields a nonempty family of words closed
under the universal pairing rule, hence a balanced obstructing word.
-/

namespace Proof.Kempe

open Konig

def Threat (s : List ℕ) (w : Fin s.sum → Colour) : Prop :=
  ∃ x, Obstruction x ∧ shape x = s ∧ x.flatten = List.ofFn w

def Within (n : ℕ) (w : Rings Colour) : Prop :=
  ∀ a : Colour, n / 4 ≤ w.flatten.count a ∧ w.flatten.count a ≤ (n + 3) / 4

def Wins (s : List ℕ) : Prop :=
  ∀ w, shape w = s → Within s.sum w → ¬Obstruction w

theorem list_indices {A : Type} {l : List A} {n : ℕ} (h : l.length = n) :
    ∃ pos : Fin n → A, List.ofFn pos = l := by
  subst n
  exact ⟨l.get,List.ofFn_get _⟩

theorem count_indices {n : ℕ} (w : Fin n → Colour) (i : Colour) :
    (List.ofFn w).count i = (classOf w i).ncard := by
  rw [List.ofFn_eq_map, List.count_eq_length_filter, List.filter_map, List.length_map,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _), ← Set.ncard_coe_finset]
  congr 1
  ext j
  simp [classOf]

theorem threat_switches (s : List ℕ) : CanSwitch (Threat s) := by
  classical
  rintro w ⟨_,⟨E,L,R,l,r,t,hb,hn,c,hc,rfl⟩,he,hf⟩
  rw [draw_shape] at he
  rw [draw_flatten] at hf
  obtain ⟨pos,hp⟩ := list_indices (l := t.flatten) (n := s.sum) (by
    rw [List.length_flatten, ← he]; rfl)
  have ht : Terminals r pos := by
    constructor
    · have h := List.nodup_iff_injective_get.mp (show (List.ofFn pos).Nodup by rw [hp]; exact hb.nodup)
      intro i j e
      have h' := h (a₁ := Fin.cast (List.length_ofFn.symm) i)
        (a₂ := Fin.cast (List.length_ofFn.symm) j) (by simpa using e)
      simpa using h'
    · intro j
      exact hb.leaf _ (by rw [←hp, List.ofFn_eq_map]; exact List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩)
  have hw : Realizes l r pos w := by
    refine ⟨c,hc,List.ofFn_injective ?_⟩
    rw [← List.map_ofFn, hp, hf]
  intro a b hab hle
  obtain ⟨f,hm,hs⟩ := terminal_switches l ht w hw a b hab hle
  refine ⟨f,hm,?_⟩
  intro u hu
  obtain ⟨d,hd,ed⟩ := hs u hu
  refine ⟨draw d t,⟨E,L,R,l,r,t,hb,hn,d,hd,rfl⟩, (draw_shape _ _).trans he,?_⟩
  rw [draw_flatten, ← hp, List.map_ofFn, ed]

theorem balanced_threat {s : List ℕ} {x : Rings Colour} (h : Obstruction x) (he : shape x = s) :
    ∃ y, Obstruction y ∧ shape y = s ∧ Within s.sum y := by
  obtain ⟨w,hw⟩ := list_indices (l := x.flatten) (n := s.sum) (by
    rw [List.length_flatten, ← he]; rfl)
  obtain ⟨z,⟨y,hy,hy',hf⟩,hb⟩ := balanced_exists (threat_switches s) ⟨w,x,h,he,hw.symm⟩
  refine ⟨y,hy,hy',?_⟩
  intro i
  rw [hf, count_indices]
  simpa only [Nat.card_fin] using hb.bounds i

theorem Wins.solve {E L R : Type} [Fintype E] {l : E → L} {r : E → R} {t : Rings E}
    (h : Wins (shape t)) (ht : Boundary r t)
    (hl : ∀ i, {e | l e = i}.ncard ≤ 4) (hr : ∀ i, {e | r e = i}.ncard ≤ 4) :
    Solved l r t := by
  by_contra hn
  obtain ⟨c,hc⟩ := colour 4 l r hl hr
  have he : Obstruction (draw c t) := ⟨E,L,R,l,r,t,ht,hn,c,hc,rfl⟩
  obtain ⟨y,hy,hs,hb⟩ := balanced_threat he (draw_shape _ _)
  exact h y hs hb hy

theorem wins_empty : Wins [] := by
  rintro (_ | ⟨l,t⟩) he _ h
  · exact h.bad (by simp [Good])
  · simp [shape] at he

end Proof.Kempe
