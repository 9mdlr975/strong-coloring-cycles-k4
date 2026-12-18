import StrongColoring.Proof.RegularImage

/-!
# Deleting a family of cycles

Retain all vertices and erase the edges of the selected components.
Their vertices become isolated and can be reused for padding. The map
from surviving cycles to old cycles is injective and misses the whole
selected family.
-/

namespace Proof.ExcessReduction

open SimpleGraph Spec Decomp Conditional

variable {V : Type} {G : SimpleGraph V} {s : Set G.ConnectedComponent}

def outside (G : SimpleGraph V) (s : Set G.ConnectedComponent) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ G.connectedComponentMk x ∉ s
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun e => h.2 ((same_component h.1).symm ▸ e)⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def inclusion (G : SimpleGraph V) (s : Set G.ConnectedComponent) : outside G s →g G :=
  Hom.ofLE (fun _ _ h => h.1)

variable [Fintype V] [DecidableRel G.Adj] [DecidableRel (outside G s).Adj]

theorem outside_degree (hg : IsCycleUnion G) : IsCycleUnion (outside G s) := by
  intro x
  by_cases h : G.connectedComponentMk x ∈ s
  · left
    have he : (outside G s).neighborSet x = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ e => e.2 h
    rw [← neighbor_ncard,he,Set.ncard_empty]
  · have he : (outside G s).neighborSet x = G.neighborSet x :=
      Set.ext fun _ => ⟨fun e => e.1, fun e => ⟨e,h⟩⟩
    rw [← neighbor_ncard, he, neighbor_ncard]
    exact hg x

omit [DecidableRel (outside G s).Adj] in
theorem outside_triangles (hg : IsCycleUnion G) :
    triangleCount (outside G s) ≤ triangleCount G := by
  let f := inclusion G s
  have hf : Function.Injective f := fun _ _ e => e
  unfold triangleCount
  refine Set.ncard_le_ncard_of_injOn (ConnectedComponent.map f) ?_ ?_
  · intro C hC
    exact three_is_triangle hg ((regular_card f hf hg (triangle_regular hC)).trans hC.1)
  · intro C hC D hD
    exact regular_injective f hf hg (triangle_regular hC) (triangle_regular hD)

theorem outside_cycles (hg : IsCycleUnion G) (hs : ∀ C ∈ s, IsCycleComponent G C)
    (hn : s.Nonempty) : cycleCount (outside G s) < cycleCount G := by
  let f := inclusion G s
  have hf : Function.Injective f := fun _ _ e => e
  have hh := outside_degree (s := s) hg
  let t := {C | IsCycleComponent (outside G s) C}
  let u := ConnectedComponent.map f '' t
  have he : u.ncard = cycleCount (outside G s) := by
    apply Set.InjOn.ncard_image
    intro C hC D hD
    exact regular_injective f hf hg (cycle_regular hh hC) (cycle_regular hh hD)
  rw [← he]
  refine Set.ncard_lt_ncard ?_
  constructor
  · rintro _ ⟨C,hC,rfl⟩
    exact regular_map_cycle f hf hg (cycle_regular hh hC)
  · intro h
    obtain ⟨D,hD⟩ := hn
    obtain ⟨C,hC,rfl⟩ := h (hs D hD)
    obtain ⟨x,hx⟩ := C.nonempty_supp
    have he : G.connectedComponentMk x = C.map f := map_mem f hx
    have hx' : ((outside G s).neighborSet x).Nonempty :=
      (Set.ncard_pos (Set.toFinite _)).mp (by rw [cycle_regular hh hC x hx]; decide)
    obtain ⟨y,e⟩ := hx'
    exact e.2 (he.symm ▸ hD)

end Proof.ExcessReduction
