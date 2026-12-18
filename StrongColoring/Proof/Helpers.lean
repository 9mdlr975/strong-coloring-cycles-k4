import StrongColoring.Spec.Defs

/-!
# Fibres, degrees and connected components

We count the occupied fibres of a map. No assumption of surjectivity on the
ambient type of labels is needed.
-/

namespace Proof

open SimpleGraph

/-- Two vertices of a fibre clique are adjacent exactly when they are distinct
and have the same label. -/
theorem cliquesOf_adj_iff {V ι : Type*} (p : V → ι) (u v : V) :
    (Spec.cliquesOf p).Adj u v ↔ u ≠ v ∧ p u = p v := by
  simp [Spec.cliquesOf, SimpleGraph.fromRel_adj, eq_comm, and_comm]

variable {V ι : Type*}

theorem ncard_filter [Fintype V] (r : V → Prop) [DecidablePred r] :
    {v | r v}.ncard = (Finset.univ.filter r).card := by
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]

theorem ncard_fibres [Fintype V] (f : V → ι) (s : Finset ι) :
    {v | f v ∈ s}.ncard = ∑ i ∈ s, {v | f v = i}.ncard := by
  classical
  simp only [ncard_filter]
  exact (Finset.sum_card_fiberwise_eq_card_filter Finset.univ s f).symm

theorem fibre_le_of_occupied [Finite V] (f : V → ι) {k : ℕ}
    (h : ∀ x, {v | f v = f x}.ncard ≤ k) (i : ι) : {v | f v = i}.ncard ≤ k := by
  by_cases hi : ∃ x, f x = i
  · obtain ⟨x, rfl⟩ := hi
    exact h x
  · rw [show {v | f v = i} = ∅ from Set.eq_empty_of_forall_notMem fun x e => hi ⟨x, e⟩]
    simp

/-- Realise a bounded fibre as distinct positions in a block of size `k`. -/
theorem fibre_slots [Finite V] (f : V → ι) {k : ℕ}
    (h : ∀ i, {v | f v = i}.ncard ≤ k) :
    ∃ g : V → Fin k, ∀ x y, f x = f y → g x = g y → x = y := by
  classical
  let _ := Fintype.ofFinite V
  have he (i : ι) : Nonempty ({v | f v = i} ↪ Fin k) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact h i)
  let e (i : ι) := Classical.choice (he i)
  refine ⟨fun x => e (f x) ⟨x, rfl⟩, ?_⟩
  have aux (i j : ι) (hij : i = j) (x y : V) (hx : f x = i) (hy : f y = j)
      (eq : e i ⟨x, hx⟩ = e j ⟨y, hy⟩) : x = y := by
    subst j
    exact congrArg Subtype.val ((e i).injective eq)
  exact fun x y hxy => aux _ _ hxy x y rfl rfl

variable {G : SimpleGraph V} {x y : V}

theorem same_component (h : G.Adj x y) :
    G.connectedComponentMk x = G.connectedComponentMk y :=
  ConnectedComponent.sound h.reachable

theorem propagate (P : V → Prop) (step : ∀ u v, P u → G.Adj u v → P v)
    (hx : P x) (h : G.Reachable x y) : P y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hx
  | cons e _ ih => exact ih (step _ _ hx e)

theorem component_closed {s : Set V} (hx : x ∈ s)
    (h : ∀ u ∈ s, ∀ v, G.Adj u v → v ∈ s) :
    (G.connectedComponentMk x).supp ⊆ s := by
  intro y hy
  exact propagate (· ∈ s) (fun u v hu => h u hu v) hx
    (ConnectedComponent.eq.mp ((ConnectedComponent.mem_supp_iff _ _).mp hy).symm)

theorem neighbor_ncard (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)] :
    (G.neighborSet v).ncard = G.degree v := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]

theorem two_neighbors [Finite V] {u v w : V} (hd : (G.neighborSet x).ncard ≤ 2)
    (hu : G.Adj x u) (hv : G.Adj x v) (huv : u ≠ v) (hw : G.Adj x w) :
    w = u ∨ w = v := by
  have he : {u, v} = G.neighborSet x :=
    Set.eq_of_subset_of_ncard_le (Set.insert_subset hu (Set.singleton_subset_iff.mpr hv))
      (by rwa [Set.ncard_pair huv])
  exact show w ∈ ({u, v} : Set V) from he.symm ▸ (G.mem_neighborSet x w).mpr hw

end Proof
