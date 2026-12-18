import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Dedup
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Nat.Find

/-!
# Removing the order and orientation of wire pairs

A list of pairs records edges with multiplicity. Each ordinary slot contributes
two indistinguishable legs and each external end contributes one. Given any
pairing, we may take the first remaining leg and the least partner incident
with its slot. The lower bound for a second leg removes the last symmetry.
Every edge predicate is symmetric and intersections of masks commute.
-/

namespace Proof.Wiring

abbrev Wires := List (ℕ × ℕ)

def ends (m : Wires) : List ℕ := m.flatMap fun e => [e.1, e.2]

def incident (m : Wires) (u v : ℕ) : Prop := (u,v) ∈ m ∨ (v,u) ∈ m

def Loopless (m : Wires) : Prop := ∀ u, (u,u) ∉ m

theorem incident_of_mem {u : ℕ} {m : Wires} (h : u ∈ ends m) : ∃ v, incident m u v := by
  obtain ⟨⟨x,y⟩, he, hv⟩ := List.mem_flatMap.mp h
  simp at hv
  rcases hv with rfl | rfl
  · exact ⟨y, .inl he⟩
  · exact ⟨x, .inr he⟩

theorem ends_perm {m m' : Wires} (h : m.Perm m') : (ends m).Perm (ends m') :=
  h.flatMap_right _

@[simp] theorem ends_cons (e : ℕ × ℕ) (m : Wires) :
    ends (e :: m) = e.1 :: e.2 :: ends m := rfl

def meet (w : ℕ → ℕ → ℕ) (m : Wires) (z : ℕ) : ℕ :=
  m.foldl (fun t e => t &&& w e.1 e.2) z

theorem meet_perm (w : ℕ → ℕ → ℕ) {m m' : Wires} (h : m.Perm m') (z : ℕ) :
    meet w m z = meet w m' z := by
  induction h generalizing z with
  | nil => rfl
  | cons _ _ ih => exact ih _
  | swap x y m =>
    change meet w m (z &&& w y.1 y.2 &&& w x.1 x.2) =
      meet w m (z &&& w x.1 x.2 &&& w y.1 y.2)
    rw [Nat.and_assoc, Nat.and_assoc, Nat.and_comm (w y.1 y.2)]
  | trans _ _ ih ih' => exact (ih z).trans (ih' z)

theorem split_edge (w : ℕ → ℕ → ℕ) (hs : ∀ i j, w i j = w j i) {m : Wires}
    {u v : ℕ} (h : incident m u v) :
    ∃ t : Wires, t ⊆ m ∧ (ends m).Perm (u :: v :: ends t) ∧
      ∀ z, meet w m z = meet w t (z &&& w u v) := by
  rcases h with h | h
  · have hp := List.perm_cons_erase h
    exact ⟨_, List.erase_subset, ends_perm hp, fun z => meet_perm w hp z⟩
  · have hp := List.perm_cons_erase h
    refine ⟨_, List.erase_subset, (ends_perm hp).trans (List.Perm.swap _ _ _), ?_⟩
    intro z
    rw [meet_perm w hp, hs u v]
    rfl

/-- A good leaf costs one. An unsuccessful leaf costs more than the entire
anticipated search, so a small total certifies every branch. -/
def charge (ok : ℕ → Bool) (z : ℕ) : ℕ := if ok z then 1 else 200000

def scan (w : ℕ → ℕ → ℕ) (ok : ℕ → Bool) : ℕ → List ℕ → ℕ → ℕ → ℕ
  | 0, [], _, z => charge ok z
  | 0, _ :: _, _, _ => 200000
  | _ + 1, [], _, z => charge ok z
  | k + 1, u :: l, lo, z =>
    (l.eraseDups.map fun v =>
      if u = v ∨ v < lo then 0
      else
        let t := l.erase v
        scan w ok k t (if t.headD 0 = u then v else 0) (z &&& w u v)).sum

private theorem member_le_sum {l : List ℕ} {v : ℕ} (h : v ∈ l) : v ≤ l.sum := by
  obtain ⟨s, t, rfl⟩ := List.mem_iff_append.mp h
  rw [List.sum_append, List.sum_cons]
  omega

private theorem empty_case {m : Wires} {z : ℕ} {ok : ℕ → Bool}
    (w : ℕ → ℕ → ℕ) (h : (ends m).Perm []) (ht : charge ok z < 200000) :
    ok (meet w m z) = true := by
  cases m with
  | nil =>
    change ok z = true
    unfold charge at ht
    split at ht
    · assumption
    · omega
  | cons e m => simp at h

theorem scan_sound (w : ℕ → ℕ → ℕ) (hs : ∀ i j, w i j = w j i) (ok : ℕ → Bool)
    (k : ℕ) (l : List ℕ) (lo z : ℕ) (m : Wires) (hl : (ends m).Perm l)
    (hfree : Loopless m) (hlo : ∀ v, incident m (l.headD 0) v → lo ≤ v)
    (ht : scan w ok k l lo z < 200000) : ok (meet w m z) = true := by
  classical
  induction k generalizing m l lo z with
  | zero =>
    cases l with
    | nil => exact empty_case w hl ht
    | cons => simp [scan] at ht
  | succ k ih =>
    cases l with
    | nil => exact empty_case w hl ht
    | cons u l =>
      obtain hex := incident_of_mem (hl.mem_iff.mpr List.mem_cons_self)
      let v := Nat.find hex
      have hv : incident m u v := Nat.find_spec hex
      have hne : u ≠ v := by
        intro he
        have hh : incident m u u := he.symm ▸ hv
        exact hfree u (hh.elim id id)
      have hle : lo ≤ v := hlo v hv
      obtain ⟨t, hsub, hperm, he⟩ := split_edge w hs hv
      have hvl : (v :: ends t).Perm l := (hperm.symm.trans hl).cons_inv
      have hmem := hvl.mem_iff.mp List.mem_cons_self
      have htl : (ends t).Perm (l.erase v) := (hvl.trans (List.perm_cons_erase hmem)).cons_inv
      rw [he]
      apply ih (l.erase v) (if (l.erase v).headD 0 = u then v else 0) _ t htl
        (fun i hi => hfree i (hsub hi))
      · intro j hj
        split
        · rename_i e
          rw [e] at hj
          exact Nat.find_min' hex (hj.imp (fun a => hsub a) (fun a => hsub a))
        · exact Nat.zero_le _
      · rw [scan] at ht
        refine lt_of_le_of_lt (member_le_sum (List.mem_map.mpr
          ⟨v, List.mem_eraseDups.mpr hmem, ?_⟩)) ht
        simp only [hne, not_lt.mpr hle, or_self, ↓reduceIte]

end Proof.Wiring
