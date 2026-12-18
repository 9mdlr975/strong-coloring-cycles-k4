import StrongColoring.Proof.LemmaA
import StrongColoring.Proof.RegularImage
import StrongColoring.Proof.CycleSelection

/-!
# Hall deficiency at most one

Every surviving regular component is an entire missed cycle. There is at
most one and it is a triangle. The transversal takes the fourth colour.

This uses the cycle-hitting approach discussed in McDonald and Puleo (2022)
and the independent-transversal background of P. E. Haxell (2004),
doi:10.1017/S0963548304006157. For related reductions see A. Dalal,
J. McDonald and S. Shan (2026), doi:10.1016/j.disc.2025.114696,
arXiv:2406.17723.
-/

namespace Proof

open SimpleGraph Spec Decomp ElementaryIT

variable {V : Type} [Fintype V] {G : SimpleGraph V} {p : V → V} {s : Set V}

private theorem residual_blocks (hp : IsFourBlockPartition p) (hs : Picks G p s)
    (i : V) : {x : ↥sᶜ | p x.val = i}.ncard ≤ 3 := by
  classical
  refine fibre_le_of_occupied (fun x : ↥sᶜ => p x.val) (k := 3) ?_ i
  intro x
  obtain ⟨y,hy,he⟩ := hs.hits x.val
  let t := {w : ↥sᶜ | p w.val = p x.val}
  have h : Subtype.val '' t ⊂ {v | p v = p x.val} := by
    constructor
    · rintro _ ⟨z,hz,rfl⟩
      exact hz
    · intro h
      obtain ⟨z,_,hz⟩ := h (show y ∈ _ from he)
      exact z.property (hz.symm ▸ hy)
  have hl := Set.ncard_lt_ncard h
  rw [Set.ncard_image_of_injective _ Subtype.val_injective, hp x.val] at hl
  exact Nat.le_of_lt_succ hl

private theorem residual_forest [DecidableRel G.Adj] (hg : IsCycleUnion G)
    (s : Set V) [Fintype ↥sᶜ] [DecidableRel (G.induce sᶜ).Adj]
    (ht : ∀ C : G.ConnectedComponent, IsCycleComponent G C → Missed s C → IsTriangleComponent G C)
    (hu : ∀ C D : G.ConnectedComponent, IsCycleComponent G C → IsCycleComponent G D →
      Missed s C → Missed s D → C = D) : IsOneTriangleLinearForest (G.induce sᶜ) := by
  let H := G.induce sᶜ
  let f : H →g G := (Embedding.induce _).toHom
  have hf : Function.Injective f := Subtype.val_injective
  have missed (C : H.ConnectedComponent) (hc : Regular C) : Missed s (C.map f) := by
    intro x hx
    rw [← regular_image f hf hg hc] at hx
    obtain ⟨y,_,rfl⟩ := hx
    exact y.property
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [← neighbor_ncard, ← Set.ncard_image_of_injective _ hf]
    refine (Set.ncard_le_ncard (t := G.neighborSet (f x)) ?_).trans ?_
    · rintro _ ⟨y,hy,rfl⟩
      exact f.map_adj hy
    · rw [neighbor_ncard]; exact degree_bound hg _
  · intro C hc
    have hr : Regular C := fun x hx => (neighbor_ncard _ _).trans (hc x hx)
    have h := ht (C.map f) (regular_map_cycle f hf hg hr) (missed C hr)
    exact hr.triangle ((regular_card f hf hg hr).symm.trans h.1)
  · rw [triangleCount, Set.ncard_le_one]
    intro C hc D hd
    have h := triangle_regular hc
    have k := triangle_regular hd
    exact regular_injective f hf hg h k
      (hu _ _ (regular_map_cycle f hf hg h) (regular_map_cycle f hf hg k)
        (missed C h) (missed D k))

omit [Fintype V] in
theorem add_fourth (hs : Picks G p s)
    (h : (G.induce sᶜ ⊔ cliquesOf (fun x : ↥sᶜ => p x.val)).Colorable 3) :
    (G ⊔ cliquesOf p).Colorable 4 := by
  classical
  obtain ⟨c⟩ := h
  let d (x : V) := if hx : x ∈ s then Fin.last 3 else Fin.castSucc (c ⟨x,hx⟩)
  refine ⟨Coloring.mk d ?_⟩
  intro x y e eq
  unfold d at eq
  rw [sup_adj, cliquesOf_adj_iff] at e
  split at eq <;> rename_i hx <;> split at eq <;> rename_i hy
  · exact e.elim (hs.indep x hx y hy) (fun h => h.1 (hs.inj hx hy h.2))
  · exact Fin.castSucc_ne_last _ eq.symm
  · exact Fin.castSucc_ne_last _ eq
  · apply c.valid _ (Fin.castSucc_injective 3 eq)
    rw [sup_adj, induce_adj, cliquesOf_adj_iff]
    exact e.imp id (fun he => ⟨fun h => he.1 (congrArg Subtype.val h), he.2⟩)

theorem TheoremDDeficiencyLeOne : Spec.TheoremDDeficiencyLeOne := by
  classical
  intro V _ G _ p hg hp hd
  obtain ⟨s,hs,ht,hu⟩ := cycle_selection hg hp hd
  exact add_fourth hs (one_triangle (fun x : ↥sᶜ => p x.val)
    (residual_forest hg s ht hu) (residual_blocks hp hs))

theorem TheoremDSeven : Spec.TheoremDSeven :=
  Conditional.assemblyTheoremDSeven TheoremDDeficiencyLeOne SevenTrianglesImpliesDeficiencyLeOne

end Proof
