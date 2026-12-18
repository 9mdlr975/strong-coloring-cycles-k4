import StrongColoring.Proof.Alternation
import StrongColoring.Proof.Representatives
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Successor choices for the base graph

Hall selection gives every degree-two vertex a distinct neighbour which
offers it first. This replaces the choice of an orientation of each cycle.
-/

namespace Proof.ElementaryIT

open SimpleGraph

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem neighbour_hall (hd : ∀ v, G.degree v ≤ 2)
    (s : Set V) (hs : ∀ v ∈ s, G.degree v = 2) :
    s.ncard ≤ {w | ∃ v ∈ s, G.Adj v w}.ncard := by
  classical
  let t := {w | ∃ v ∈ s, G.Adj v w}
  let f := fun x y => if G.Adj x y then 1 else 0
  have left (v : V) (hv : v ∈ s.toFinset) : ∑ w ∈ t.toFinset, f v w = 2 := by
    have he : t.toFinset.filter (G.Adj v) = G.neighborFinset v := by
      ext w
      simp only [Finset.mem_filter, Set.mem_toFinset, mem_neighborFinset]
      exact ⟨And.right, fun h => ⟨⟨v, Set.mem_toFinset.mp hv, h⟩, h⟩⟩
    unfold f
    rw [← Finset.card_filter, he, card_neighborFinset_eq_degree, hs v (Set.mem_toFinset.mp hv)]
  have right (w : V) : ∑ v ∈ s.toFinset, f v w ≤ 2 := by
    unfold f
    rw [← Finset.card_filter]
    refine le_trans (Finset.card_le_card (t := G.neighborFinset w) ?_) ?_
    · intro v hv
      exact (mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hv).2.symm
    · rw [card_neighborFinset_eq_degree]; exact hd _
  have h : s.toFinset.card * 2 ≤ t.toFinset.card * 2 := by
    calc
      _ = ∑ v ∈ s.toFinset, ∑ w ∈ t.toFinset, f v w := by
        rw [Finset.sum_congr rfl left, Finset.sum_const, smul_eq_mul]
      _ ≤ _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_le_card_nsmul _ _ _ (fun w _ => right w)
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  exact Nat.le_of_mul_le_mul_right h (by decide)

theorem base_arrows [Nonempty V] (hd : ∀ v, G.degree v ≤ 2) :
    ∃ d : Arrows V, (∀ x y, d.edge x y → G.Adj x y) ∧
      ∀ y, G.degree y = 2 → ∃ x, d.edge x y := by
  let s := {v | G.degree v = 2}
  obtain ⟨f, hf, he⟩ := representatives s G.Adj (fun t ht => neighbour_hall hd t (fun _ h => ht h))
  let d : Arrows V :=
    { edge := fun x y => y ∈ s ∧ f y = x
      irreflexive := fun x h => (he x h.1).ne h.2.symm
      unique := fun _ _ _ h k => hf h.1 k.1 (h.2.trans k.2.symm) }
  refine ⟨d, ?_, fun y hy => ⟨f y, hy, rfl⟩⟩
  rintro x y ⟨hy,rfl⟩
  exact (he y hy).symm

end Proof.ElementaryIT
