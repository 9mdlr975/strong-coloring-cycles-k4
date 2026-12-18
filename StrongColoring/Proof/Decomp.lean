import StrongColoring.Proof.Helpers
import StrongColoring.Spec.Conditional

/-!
# Component accounting

Each triangle saves one place compared with a square. Longer components
and vertices from outside the family consume these savings. The same identity
gives both the seven-triangle bound and the bound on the interface at a cut.
-/

namespace Proof.Decomp

open SimpleGraph Spec

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem isolated_supp {x : V} (h : G.degree x = 0) :
    (G.connectedComponentMk x).supp = {x} := by
  refine Set.Subset.antisymm (component_closed (Set.mem_singleton x) ?_)
    (Set.singleton_subset_iff.mpr rfl)
  intro u hu y e
  have he : u = x := hu
  subst u
  exact False.elim ((G.degree_eq_zero_iff_notMem_support x).mp h ⟨y, e⟩)

theorem regular_of_cycle (hg : IsCycleUnion G) {C : G.ConnectedComponent}
    (hc : IsCycleComponent G C) (x : V) (hx : G.connectedComponentMk x = C) :
    G.degree x = 2 := by
  rcases hg x with h | h
  · change 3 ≤ C.supp.ncard at hc
    rw [← hx, isolated_supp h, Set.ncard_singleton] at hc
    omega
  · exact h

theorem three_is_triangle (hg : IsCycleUnion G) {C : G.ConnectedComponent}
    (hc : C.supp.ncard = 3) : IsTriangleComponent G C := by
  refine ⟨hc, ?_⟩
  intro x y hx hy hxy
  have sub : G.neighborSet x ⊆ C.supp \ {x} := by
    intro u hu
    have e := (G.mem_neighborSet x u).mp hu
    exact ⟨(same_component e).symm.trans hx, e.ne.symm⟩
  have eq : G.neighborSet x = C.supp \ {x} := by
    refine Set.eq_of_subset_of_ncard_le sub ?_
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr (show x ∈ C.supp from hx)),
      Set.ncard_singleton, hc, neighbor_ncard, regular_of_cycle hg (le_of_eq hc.symm) x hx]
  exact (G.mem_neighborSet x y).mp (eq.symm ▸ (show y ∈ C.supp \ {x} from ⟨hy, hxy.symm⟩))

/-- Block labels seen from the given family of components. -/
def blocks (p : V → V) (s : Set G.ConnectedComponent) : Set V :=
  {b | ∃ v, G.connectedComponentMk v ∈ s ∧ p v = b}

/-- Vertices in those blocks whose own components lie outside the family. -/
def ports (p : V → V) (s : Set G.ConnectedComponent) : Set V :=
  {v | p v ∈ blocks p s ∧ G.connectedComponentMk v ∉ s}

noncomputable def excess (s : Finset G.ConnectedComponent) : ℕ :=
  ∑ c ∈ s, (c.supp.ncard - 4)

omit [DecidableRel G.Adj] in
theorem slots (p : V → V) (hp : IsFourBlockPartition p) (s : Finset G.ConnectedComponent) :
    (∑ c ∈ s, c.supp.ncard) + (ports p (s : Set G.ConnectedComponent)).ncard =
      4 * (blocks p (s : Set G.ConnectedComponent)).ncard := by
  classical
  let b := blocks p (s : Set G.ConnectedComponent)
  let a := {x | G.connectedComponentMk x ∈ s}
  have h : a ∪ ports p (s : Set G.ConnectedComponent) = {x | p x ∈ b.toFinset} := by
    ext x
    rw [Set.mem_ofPred, Set.mem_toFinset]
    constructor
    · rintro (hx | hx)
      · exact ⟨x, hx, rfl⟩
      · exact hx.1
    · intro hx
      by_cases hy : G.connectedComponentMk x ∈ s
      · exact Or.inl hy
      · exact Or.inr ⟨hx, hy⟩
  have hd : Disjoint a (ports p (s : Set G.ConnectedComponent)) :=
    Set.disjoint_left.mpr (fun _ hx hy => hy.2 hx)
  have ha : a.ncard = ∑ c ∈ s, c.supp.ncard := ncard_fibres G.connectedComponentMk s
  rw [← ha, ← Set.ncard_union_eq hd, h, ncard_fibres]
  calc
    _ = ∑ _ ∈ b.toFinset, 4 := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      obtain ⟨x, _, rfl⟩ := Set.mem_toFinset.mp hi
      exact hp x
    _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm, Set.ncard_eq_toFinset_card']

theorem accounting (hg : IsCycleUnion G) (p : V → V) (hp : IsFourBlockPartition p)
    (s : Finset G.ConnectedComponent) (hs : ∀ c ∈ s, IsCycleComponent G c) :
    4 * s.card + excess s + (ports p (s : Set G.ConnectedComponent)).ncard =
      4 * (blocks p (s : Set G.ConnectedComponent)).ncard +
        {c ∈ (s : Set G.ConnectedComponent) | IsTriangleComponent G c}.ncard := by
  classical
  have h : (∑ c ∈ s, c.supp.ncard) + (s.filter (IsTriangleComponent G)).card =
      4 * s.card + excess s := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib, mul_comm,
      ← smul_eq_mul, ← Finset.sum_const, excess, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro c hc
    have hle : 3 ≤ c.supp.ncard := hs c hc
    split
    · rename_i ht
      have : c.supp.ncard = 3 := ht.1
      omega
    · rename_i ht
      have : c.supp.ncard ≠ 3 := fun he => ht (three_is_triangle hg he)
      omega
  have ht : {c ∈ (s : Set G.ConnectedComponent) | IsTriangleComponent G c}.ncard =
      (s.filter (IsTriangleComponent G)).card := by
    rw [show {c ∈ (s : Set G.ConnectedComponent) | IsTriangleComponent G c} =
      ↑(s.filter (IsTriangleComponent G)) by ext; simp]
    exact Set.ncard_coe_finset _
  rw [← h, ht, ← slots p hp s, Nat.add_right_comm]

theorem interface_bound (hg : IsCycleUnion G) (p : V → V) (hp : IsFourBlockPartition p)
    (s : Set G.ConnectedComponent) (hs : ∀ c ∈ s, IsCycleComponent G c) :
    4 * s.ncard + (∑ c ∈ s.toFinite.toFinset, (c.supp.ncard - 4)) +
      (ports p s).ncard ≤ 4 * (blocks p s).ncard + triangleCount G := by
  classical
  have h := accounting hg p hp s.toFinite.toFinset (by simpa using hs)
  rw [Set.Finite.coe_toFinset] at h
  rw [Set.ncard_eq_toFinset_card s]
  exact h.trans_le (Nat.add_le_add_left (Set.ncard_le_ncard (fun _ hx => hx.2)
    (Set.toFinite {c | IsTriangleComponent G c})) _)

theorem hall_without_triangles (hg : IsCycleUnion G) (p : V → V)
    (hp : IsFourBlockPartition p) (s : Set G.ConnectedComponent)
    (hs : ∀ c ∈ s, IsCycleComponent G c)
    (ht : ∀ c ∈ s, ¬ IsTriangleComponent G c) : s.ncard ≤ (blocks p s).ncard := by
  classical
  have h := accounting hg p hp s.toFinite.toFinset (by simpa using hs)
  rw [Set.Finite.coe_toFinset, show {c ∈ s | IsTriangleComponent G c} = ∅ from
    Set.eq_empty_of_forall_notMem (fun c hc => ht c hc.1 hc.2), Set.ncard_empty] at h
  rw [Set.ncard_eq_toFinset_card s]
  omega

theorem SevenTrianglesImpliesDeficiencyLeOne :
    Conditional.SevenTrianglesImpliesDeficiencyLeOne := by
  intro V _ G _ p hg hp ht s hs
  change s.ncard ≤ (blocks p s).ncard + 1
  have h := interface_bound hg p hp s hs
  omega

end Proof.Decomp
