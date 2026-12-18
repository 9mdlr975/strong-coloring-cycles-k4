import StrongColoring.Proof.Decomp

/-!
# Regular components under restriction

In a graph of maximum degree two, an injectively mapped regular component
already uses the entire neighbourhood of each vertex in its image. Thus it
maps onto a whole component. This applies both to induced subgraphs and to
the deletion of entire sets of cycle edges.
-/

namespace Proof.Decomp

open SimpleGraph Spec

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

def Regular (C : H.ConnectedComponent) : Prop :=
  ∀ x ∈ C.supp, (H.neighborSet x).ncard = 2

theorem map_mem (f : H →g G) {C : H.ConnectedComponent} {x : W} (hx : x ∈ C.supp) :
    f x ∈ (C.map f).supp := by
  rw [ConnectedComponent.mem_supp_iff, ← ConnectedComponent.map_mk,
    (C.mem_supp_iff x).mp hx]

theorem neighbors_in {C : H.ConnectedComponent} {x : W} (hx : x ∈ C.supp) :
    H.neighborSet x ⊆ C.supp \ {x} := by
  intro y hy
  have e := (H.mem_neighborSet x y).mp hy
  exact ⟨(same_component e).symm.trans hx, e.ne.symm⟩

theorem triangle_regular {C : H.ConnectedComponent} (ht : IsTriangleComponent H C) :
    Regular C := by
  intro x hx
  have h : H.neighborSet x = C.supp \ {x} :=
    Set.Subset.antisymm (neighbors_in hx) (fun y hy => ht.2 x y hx hy.1 (Ne.symm hy.2))
  have hc : C.supp.ncard = 3 := ht.1
  rw [h, Set.ncard_sdiff_singleton_of_mem hx, hc]

theorem Regular.is_cycle [Finite W] {C : H.ConnectedComponent} (hr : Regular C) : IsCycleComponent H C := by
  obtain ⟨x,hx⟩ := C.nonempty_supp
  have h := Set.ncard_le_ncard (neighbors_in hx)
  rw [hr x hx, Set.ncard_sdiff_singleton_of_mem hx] at h
  change 3 ≤ C.supp.ncard
  omega

theorem Regular.triangle [Finite W] {C : H.ConnectedComponent} (hr : Regular C) (hs : C.supp.ncard = 3) :
    IsTriangleComponent H C := by
  refine ⟨hs, ?_⟩
  intro x y hx hy hxy
  have hx' : x ∈ C.supp := hx
  have he : H.neighborSet x = C.supp \ {x} :=
    Set.eq_of_subset_of_ncard_le (neighbors_in hx') (by
      rw [Set.ncard_sdiff_singleton_of_mem hx', hs, hr x hx'])
  exact (H.mem_neighborSet x y).mp (he.symm ▸ (show y ∈ C.supp \ {x} from ⟨hy, hxy.symm⟩))

variable [Fintype V] [DecidableRel G.Adj]

theorem degree_bound (hg : IsCycleUnion G) (x : V) : G.degree x ≤ 2 := by
  rcases hg x with h | h <;> omega

theorem image_neighbors (f : H →g G) (hf : Function.Injective f)
    (hg : IsCycleUnion G) (x : W) (hx : (H.neighborSet x).ncard = 2) :
    f '' H.neighborSet x = G.neighborSet (f x) := by
  refine Set.eq_of_subset_of_ncard_le ?_ ?_
  · rintro _ ⟨y,hy,rfl⟩
    exact f.map_adj hy
  · rw [Set.ncard_image_of_injective _ hf, hx, neighbor_ncard]
    exact degree_bound hg _

theorem regular_image (f : H →g G) (hf : Function.Injective f)
    (hg : IsCycleUnion G) {C : H.ConnectedComponent} (hc : Regular C) :
    f '' C.supp = (C.map f).supp := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact map_mem f hx
  obtain ⟨u,hu⟩ := C.nonempty_supp
  have he : G.connectedComponentMk (f u) = C.map f := map_mem f hu
  rw [← he]
  apply component_closed (Set.mem_image_of_mem f hu)
  rintro _ ⟨x,hx,rfl⟩ y e
  have h : y ∈ G.neighborSet (f x) := e
  rw [← image_neighbors f hf hg x (hc x hx)] at h
  obtain ⟨z,hz,rfl⟩ := h
  exact Set.mem_image_of_mem f (neighbors_in hx hz).1

theorem regular_card (f : H →g G) (hf : Function.Injective f)
    (hg : IsCycleUnion G) {C : H.ConnectedComponent} (hc : Regular C) :
    (C.map f).supp.ncard = C.supp.ncard := by
  rw [← regular_image f hf hg hc, Set.ncard_image_of_injective _ hf]

theorem regular_injective (f : H →g G) (hf : Function.Injective f)
    (hg : IsCycleUnion G) {C D : H.ConnectedComponent} (hc : Regular C) (hd : Regular D)
    (he : C.map f = D.map f) : C = D := by
  apply ConnectedComponent.supp_injective
  apply Set.image_injective.mpr hf
  rw [regular_image f hf hg hc, regular_image f hf hg hd, he]

theorem regular_map_cycle [Finite W] (f : H →g G) (hf : Function.Injective f)
    (hg : IsCycleUnion G) {C : H.ConnectedComponent} (hc : Regular C) :
    IsCycleComponent G (C.map f) := by
  change 3 ≤ (C.map f).supp.ncard
  rw [regular_card f hf hg hc]
  exact hc.is_cycle

theorem cycle_regular [Fintype W] [DecidableRel H.Adj] (hh : IsCycleUnion H)
    {C : H.ConnectedComponent} (hc : IsCycleComponent H C) : Regular C := by
  intro x hx
  rw [neighbor_ncard, regular_of_cycle hh hc x hx]

end Proof.Decomp
