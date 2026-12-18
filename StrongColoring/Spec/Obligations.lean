import StrongColoring.Spec.Headlines
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Non-Vacuity Obligations and Sanity Witnesses

Provides all non-vacuity obligations (`O1`, `O2`) for the frozen headline
specifications, together with explicit finite sanity witnesses checking
`Spec.triangleCount` on `C_3`, `C_4`, `C_8`, a `4`-vertex triangle-plus-isolate
graph, and a `6`-vertex triangle-plus-`P_3` linear forest.
-/

namespace Spec.Witnesses

open SimpleGraph

/-! ### Cycle-graph connectivity and triangle counts -/

private lemma cycleGraph_reachable_zero {m : ℕ} :
    ∀ u : Fin (m + 3), (cycleGraph (m + 3)).Reachable ⟨0, by omega⟩ u := by
  intro ⟨k, hk⟩
  induction k with
  | zero => exact Reachable.refl _
  | succ k ih =>
    have hprev := ih (by omega)
    have hadj : (cycleGraph (m + 3)).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
      rw [cycleGraph_adj]
      right
      ext
      simp only [Fin.val_sub, Fin.val_one, Nat.mod_eq_of_lt (by omega : 1 < m + 3)]
      have hsum : m + 3 - k + (k + 1) = (m + 3) + 1 := by omega
      rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    exact hprev.trans hadj.reachable

private lemma cycleGraph_connectedComponent_eq {m : ℕ}
    (C : (cycleGraph (m + 3)).ConnectedComponent) :
    C = (cycleGraph (m + 3)).connectedComponentMk ⟨0, by omega⟩ := by
  induction C using Quot.ind with
  | _ v =>
    exact ConnectedComponent.eq.mpr (cycleGraph_reachable_zero v).symm

private lemma cycleGraph_component_ncard {m : ℕ}
    (C : (cycleGraph (m + 3)).ConnectedComponent) :
    {v : Fin (m + 3) | (cycleGraph (m + 3)).connectedComponentMk v = C}.ncard = m + 3 := by
  have hset : {v : Fin (m + 3) | (cycleGraph (m + 3)).connectedComponentMk v = C} = Set.univ := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [cycleGraph_connectedComponent_eq C,
      cycleGraph_connectedComponent_eq ((cycleGraph (m + 3)).connectedComponentMk v)]
  rw [hset, Set.ncard_univ, Nat.card_fin]

/-- `cycleGraph 3` has exactly `1` triangle component. -/
theorem triangleCount_cycleGraph_three : Spec.triangleCount (cycleGraph 3) = 1 := by
  unfold Spec.triangleCount
  have hset :
      {C : (cycleGraph 3).ConnectedComponent | Spec.IsTriangleComponent (cycleGraph 3) C} =
        {(cycleGraph 3).connectedComponentMk 0} := by
    ext C
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro _
      exact cycleGraph_connectedComponent_eq (m := 0) C
    · intro hC
      subst hC
      refine ⟨cycleGraph_component_ncard (m := 0) _, ?_⟩
      have hall : ∀ u v : Fin 3, u ≠ v → (cycleGraph 3).Adj u v := by decide
      intro u v _ _ huv
      exact hall u v huv
  rw [hset, Set.ncard_singleton]

/-- `cycleGraph 4` has `0` triangle components. -/
theorem triangleCount_cycleGraph_four : Spec.triangleCount (cycleGraph 4) = 0 := by
  unfold Spec.triangleCount
  have hset :
      {C : (cycleGraph 4).ConnectedComponent | Spec.IsTriangleComponent (cycleGraph 4) C} = ∅ := by
    ext C
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro htri
    have hcard := cycleGraph_component_ncard (m := 1) C
    have h3 := htri.1
    rw [hcard] at h3
    omega
  rw [hset, Set.ncard_empty]

/-- `cycleGraph 8` has `0` triangle components. -/
theorem triangleCount_cycleGraph_eight : Spec.triangleCount (cycleGraph 8) = 0 := by
  unfold Spec.triangleCount
  have hset :
      {C : (cycleGraph 8).ConnectedComponent | Spec.IsTriangleComponent (cycleGraph 8) C} = ∅ := by
    ext C
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro htri
    have hcard := cycleGraph_component_ncard (m := 5) C
    have h3 := htri.1
    rw [hcard] at h3
    omega
  rw [hset, Set.ncard_empty]

/-- The `8`-cycle with block partition `v ↦ v / 4` satisfies all hypotheses of
`Spec.TheoremDTwelve`, `Spec.TheoremDSeven`, and `Spec.TheoremDDeficiencyLeOne`. -/
theorem witness_cycleGraph_eight :
    Spec.IsCycleUnion (cycleGraph 8) ∧
    Spec.IsFourBlockPartition (fun v : Fin 8 => (⟨v.val / 4, by omega⟩ : Fin 8)) ∧
    Spec.triangleCount (cycleGraph 8) = 0 ∧
    Spec.CycleBlockHallDeficiencyLeOne (cycleGraph 8)
      (fun v : Fin 8 => (⟨v.val / 4, by omega⟩ : Fin 8)) := by
  refine ⟨?_, ?_, triangleCount_cycleGraph_eight, ?_⟩
  · intro v
    right
    revert v
    decide
  · intro v
    rw [Set.ncard_eq_toFinset_card']
    have hcard :
        (Finset.univ.filter fun w : Fin 8 =>
          (⟨w.val / 4, by omega⟩ : Fin 8) = ⟨v.val / 4, by omega⟩).card = 4 := by
      revert v
      decide
    simpa [Set.toFinset_ofPred] using hcard
  · intro S _
    have hsub : S ⊆ {(cycleGraph 8).connectedComponentMk 0} := by
      intro C _
      exact Set.mem_singleton_iff.mpr (cycleGraph_connectedComponent_eq (m := 5) C)
    have hle : S.ncard ≤ 1 := by
      calc S.ncard
        _ ≤ ({(cycleGraph 8).connectedComponentMk 0} : Set _).ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
        _ = 1 := Set.ncard_singleton _
    omega

/-! ### Four-vertex witness with one actual triangle and one isolated vertex -/

/-- The `4`-vertex graph consisting of a triangle on `{0, 1, 2}` and an isolated vertex `3`. -/
private def trianglePlusIsolate : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ u.val < 3 ∧ v.val < 3
  symm := ⟨fun _ _ ⟨hne, hu, hv⟩ => ⟨hne.symm, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _, _⟩ => hne rfl⟩

private instance : DecidableRel trianglePlusIsolate.Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ u.val < 3 ∧ v.val < 3))

private lemma tpi_walk_preserves_three {u v : Fin 4} (w : trianglePlusIsolate.Walk u v) :
    u = 3 → v = 3 := by
  induction w with
  | nil => intro h; exact h
  | cons hadj _ _ =>
    intro hu
    subst hu
    exact absurd hadj.2.1 (by decide)

private lemma tpi_reachable_three_iff (u : Fin 4) :
    trianglePlusIsolate.Reachable 3 u ↔ u = 3 := by
  constructor
  · rintro ⟨w⟩
    exact tpi_walk_preserves_three w rfl
  · rintro rfl
    exact Reachable.refl _

private lemma tpi_reachable_zero_of_lt (u : Fin 4) (hu : u.val < 3) :
    trianglePlusIsolate.Reachable 0 u := by
  by_cases h0 : u = 0
  · subst h0; exact Reachable.refl _
  · exact SimpleGraph.Adj.reachable ⟨Ne.symm h0, by decide, hu⟩

private lemma tpi_mk_eq_zero_iff (u : Fin 4) :
    trianglePlusIsolate.connectedComponentMk u = trianglePlusIsolate.connectedComponentMk 0 ↔
      u.val < 3 := by
  constructor
  · intro h
    have hr : trianglePlusIsolate.Reachable u 0 := ConnectedComponent.eq.mp h
    by_contra hge
    have hu3 : u = 3 := by omega
    subst hu3
    have h30 : (0 : Fin 4) = 3 := (tpi_reachable_three_iff 0).mp hr
    exact absurd h30 (by decide)
  · intro hu
    exact ConnectedComponent.eq.mpr (tpi_reachable_zero_of_lt u hu).symm

private lemma tpi_mk_eq_three_iff (u : Fin 4) :
    trianglePlusIsolate.connectedComponentMk u = trianglePlusIsolate.connectedComponentMk 3 ↔
      u = 3 := by
  constructor
  · intro h
    exact (tpi_reachable_three_iff u).mp (ConnectedComponent.eq.mp h).symm
  · rintro rfl
    rfl

private lemma tpi_component_cases (C : trianglePlusIsolate.ConnectedComponent) :
    C = trianglePlusIsolate.connectedComponentMk 0 ∨
    C = trianglePlusIsolate.connectedComponentMk 3 := by
  induction C using Quot.ind with
  | _ u =>
    by_cases hu : u.val < 3
    · left; exact (tpi_mk_eq_zero_iff u).mpr hu
    · right
      have hu3 : u = 3 := by omega
      subst hu3
      rfl

private lemma tpi_zero_ncard :
    {v : Fin 4 | trianglePlusIsolate.connectedComponentMk v =
      trianglePlusIsolate.connectedComponentMk 0}.ncard = 3 := by
  have hset :
      {v : Fin 4 | trianglePlusIsolate.connectedComponentMk v =
        trianglePlusIsolate.connectedComponentMk 0} = {v : Fin 4 | v.val < 3} := by
    ext v
    exact tpi_mk_eq_zero_iff v
  rw [hset, Set.ncard_eq_toFinset_card']
  have hcard : (Finset.univ.filter fun v : Fin 4 => v.val < 3).card = 3 := by decide
  simpa [Set.toFinset_ofPred] using hcard

private lemma tpi_three_ncard :
    {v : Fin 4 | trianglePlusIsolate.connectedComponentMk v =
      trianglePlusIsolate.connectedComponentMk 3}.ncard = 1 := by
  have hset :
      {v : Fin 4 | trianglePlusIsolate.connectedComponentMk v =
        trianglePlusIsolate.connectedComponentMk 3} = {(3 : Fin 4)} := by
    ext v
    exact tpi_mk_eq_three_iff v
  rw [hset, Set.ncard_singleton]

private lemma tpi_triangleCount : Spec.triangleCount trianglePlusIsolate = 1 := by
  unfold Spec.triangleCount
  have hset :
      {C : trianglePlusIsolate.ConnectedComponent |
        Spec.IsTriangleComponent trianglePlusIsolate C} =
        {trianglePlusIsolate.connectedComponentMk 0} := by
    ext C
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro htri
      rcases tpi_component_cases C with rfl | rfl
      · rfl
      · have h1 := tpi_three_ncard
        have h3 := htri.1
        omega
    · rintro rfl
      refine ⟨tpi_zero_ncard, ?_⟩
      intro u v hu hv huv
      exact ⟨huv, (tpi_mk_eq_zero_iff u).mp hu, (tpi_mk_eq_zero_iff v).mp hv⟩
  rw [hset, Set.ncard_singleton]

/-- A `4`-vertex witness containing an actual triangle (`triangleCount = 1`) satisfying all
hypotheses of `Spec.TheoremDTwelve`, `Spec.TheoremDSeven`, and `Spec.TheoremDDeficiencyLeOne`. -/
theorem witness_triangle_four :
    Spec.IsCycleUnion trianglePlusIsolate ∧
    Spec.IsFourBlockPartition (fun _ : Fin 4 => (0 : Fin 4)) ∧
    Spec.triangleCount trianglePlusIsolate = 1 ∧
    Spec.CycleBlockHallDeficiencyLeOne trianglePlusIsolate (fun _ : Fin 4 => (0 : Fin 4)) := by
  refine ⟨?_, ?_, tpi_triangleCount, ?_⟩
  · intro v
    revert v
    decide
  · intro v
    simp [Set.ncard_univ]
  · intro S hS
    have hsub : S ⊆ {trianglePlusIsolate.connectedComponentMk 0} := by
      intro C hC
      rcases tpi_component_cases C with rfl | rfl
      · exact Set.mem_singleton _
      · have hcyc := hS _ hC
        unfold Spec.IsCycleComponent at hcyc
        rw [tpi_three_ncard] at hcyc
        omega
    have hle : S.ncard ≤ 1 := by
      calc S.ncard
        _ ≤ ({trianglePlusIsolate.connectedComponentMk 0} : Set _).ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
        _ = 1 := Set.ncard_singleton _
    omega

/-! ### Six-vertex witness for `LemmaA`: one triangle plus a `3`-vertex path `P_3` -/

/-- The `6`-vertex graph consisting of a triangle on `{0, 1, 2}` and a `3`-vertex path
`3 - 4 - 5`. -/
private def trianglePlusPathThree : SimpleGraph (Fin 6) where
  Adj u v :=
    (u ≠ v ∧ u.val < 3 ∧ v.val < 3) ∨
    (u.val = 3 ∧ v.val = 4) ∨ (u.val = 4 ∧ v.val = 3) ∨
    (u.val = 4 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 4)
  symm := ⟨by
    intro u v h
    rcases h with ⟨hne, hu, hv⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hne.symm, hv, hu⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨hne, _, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hne rfl
    · omega
    · omega
    · omega
    · omega⟩

private instance : DecidableRel trianglePlusPathThree.Adj :=
  fun u v =>
    inferInstanceAs (Decidable (
      (u ≠ v ∧ u.val < 3 ∧ v.val < 3) ∨
      (u.val = 3 ∧ v.val = 4) ∨ (u.val = 4 ∧ v.val = 3) ∨
      (u.val = 4 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 4)))

private lemma tpp_walk_lt_iff {u v : Fin 6} (w : trianglePlusPathThree.Walk u v) :
    u.val < 3 ↔ v.val < 3 := by
  induction w with
  | nil => exact Iff.rfl
  | @cons a b _ hadj _ ih =>
    have hab : a.val < 3 ↔ b.val < 3 := by
      rcases hadj with ⟨_, ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega
    exact hab.trans ih

private lemma tpp_reachable_zero_of_lt (u : Fin 6) (hu : u.val < 3) :
    trianglePlusPathThree.Reachable 0 u := by
  by_cases h0 : u = 0
  · subst h0; exact Reachable.refl _
  · exact SimpleGraph.Adj.reachable (Or.inl ⟨Ne.symm h0, by decide, hu⟩)

private lemma tpp_reachable_three_of_ge (u : Fin 6) (hu : 3 ≤ u.val) :
    trianglePlusPathThree.Reachable 3 u := by
  have h34 : trianglePlusPathThree.Adj 3 4 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h45 : trianglePlusPathThree.Adj 4 5 := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hcases : u = 3 ∨ u = 4 ∨ u = 5 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact Reachable.refl _
  · exact h34.reachable
  · exact h34.reachable.trans h45.reachable

private lemma tpp_mk_eq_zero_iff (u : Fin 6) :
    trianglePlusPathThree.connectedComponentMk u = trianglePlusPathThree.connectedComponentMk 0 ↔
      u.val < 3 := by
  constructor
  · intro h
    rcases ConnectedComponent.eq.mp h with ⟨w⟩
    exact (tpp_walk_lt_iff w).mpr (by decide)
  · intro hu
    exact ConnectedComponent.eq.mpr (tpp_reachable_zero_of_lt u hu).symm

private lemma tpp_mk_eq_three_iff (u : Fin 6) :
    trianglePlusPathThree.connectedComponentMk u = trianglePlusPathThree.connectedComponentMk 3 ↔
      3 ≤ u.val := by
  constructor
  · intro h
    rcases ConnectedComponent.eq.mp h with ⟨w⟩
    have hiff := tpp_walk_lt_iff w
    have hnot : ¬ ((3 : Fin 6).val < 3) := by decide
    have hnotu : ¬ u.val < 3 := fun hu => hnot (hiff.mp hu)
    omega
  · intro hu
    exact ConnectedComponent.eq.mpr (tpp_reachable_three_of_ge u hu).symm

private lemma tpp_component_cases (C : trianglePlusPathThree.ConnectedComponent) :
    C = trianglePlusPathThree.connectedComponentMk 0 ∨
    C = trianglePlusPathThree.connectedComponentMk 3 := by
  induction C using Quot.ind with
  | _ u =>
    by_cases hu : u.val < 3
    · left; exact (tpp_mk_eq_zero_iff u).mpr hu
    · right; exact (tpp_mk_eq_three_iff u).mpr (by omega)

private lemma tpp_zero_ncard :
    {v : Fin 6 | trianglePlusPathThree.connectedComponentMk v =
      trianglePlusPathThree.connectedComponentMk 0}.ncard = 3 := by
  have hset :
      {v : Fin 6 | trianglePlusPathThree.connectedComponentMk v =
        trianglePlusPathThree.connectedComponentMk 0} = {v : Fin 6 | v.val < 3} := by
    ext v
    exact tpp_mk_eq_zero_iff v
  rw [hset, Set.ncard_eq_toFinset_card']
  have hcard : (Finset.univ.filter fun v : Fin 6 => v.val < 3).card = 3 := by decide
  simpa [Set.toFinset_ofPred] using hcard

private lemma tpp_zero_isTriangle :
    Spec.IsTriangleComponent trianglePlusPathThree (trianglePlusPathThree.connectedComponentMk 0) := by
  refine ⟨tpp_zero_ncard, ?_⟩
  intro u v hu hv huv
  exact Or.inl ⟨huv, (tpp_mk_eq_zero_iff u).mp hu, (tpp_mk_eq_zero_iff v).mp hv⟩

private lemma tpp_three_not_isTriangle :
    ¬ Spec.IsTriangleComponent trianglePlusPathThree
        (trianglePlusPathThree.connectedComponentMk 3) := by
  intro htri
  have hadj : trianglePlusPathThree.Adj 3 5 :=
    htri.2 3 5 rfl ((tpp_mk_eq_three_iff 5).mpr (by decide)) (by decide)
  exact absurd hadj (by decide)

private lemma tpp_triangleCount : Spec.triangleCount trianglePlusPathThree = 1 := by
  unfold Spec.triangleCount
  have hset :
      {C : trianglePlusPathThree.ConnectedComponent |
        Spec.IsTriangleComponent trianglePlusPathThree C} =
        {trianglePlusPathThree.connectedComponentMk 0} := by
    ext C
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro htri
      rcases tpp_component_cases C with rfl | rfl
      · rfl
      · exact absurd htri tpp_three_not_isTriangle
    · rintro rfl
      exact tpp_zero_isTriangle
  rw [hset, Set.ncard_singleton]

/-- A `6`-vertex witness (`C_3 + P_3` with two `3`-blocks) satisfying all hypotheses of
`Spec.LemmaA`, confirming that the `3`-vertex path `P_3` is not counted as a triangle. -/
theorem witness_triangle_plus_path_three :
    Spec.IsOneTriangleLinearForest trianglePlusPathThree ∧
    Spec.IsAtMostThreeBlockPartition (fun v : Fin 6 => (⟨v.val % 2, by omega⟩ : Fin 6)) ∧
    Spec.triangleCount trianglePlusPathThree = 1 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, tpp_triangleCount⟩
  · intro v
    revert v
    decide
  · intro C hdeg
    rcases tpp_component_cases C with rfl | rfl
    · exact tpp_zero_isTriangle
    · have h3 : trianglePlusPathThree.degree 3 = 2 := hdeg 3 rfl
      have h3' : trianglePlusPathThree.degree 3 = 1 := by decide
      omega
  · rw [tpp_triangleCount]
  · intro v
    rw [Set.ncard_eq_toFinset_card']
    have hcard :
        (Finset.univ.filter fun w : Fin 6 =>
          (⟨w.val % 2, by omega⟩ : Fin 6) = ⟨v.val % 2, by omega⟩).card ≤ 3 := by
      revert v
      decide
    simpa [Set.toFinset_ofPred] using hcard

end Spec.Witnesses

/-! ### Classifier non-vacuity obligations (`O1`, `O2`) -/

namespace Spec.TheoremDTwelve

theorem O1 :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj) (p : V → V),
      Spec.IsCycleUnion G ∧ Spec.IsFourBlockPartition p ∧ Spec.triangleCount G ≤ 12 := by
  rcases Spec.Witnesses.witness_triangle_four with ⟨hCycle, hPart, hTri, _⟩
  exact ⟨Fin 4, inferInstance, _, inferInstance, fun _ => 0, hCycle, hPart, by omega⟩

theorem O2 :
    Nonempty Type ∧ (∀ V : Type, Nonempty (SimpleGraph V)) ∧ (∀ V : Type, Nonempty (V → V)) :=
  ⟨⟨Unit⟩, fun _ => ⟨⊥⟩, fun _ => ⟨id⟩⟩

end Spec.TheoremDTwelve

namespace Spec.TheoremDDeficiencyLeOne

theorem O1 :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj) (p : V → V),
      Spec.IsCycleUnion G ∧ Spec.IsFourBlockPartition p ∧
        Spec.CycleBlockHallDeficiencyLeOne G p := by
  rcases Spec.Witnesses.witness_triangle_four with ⟨hCycle, hPart, _, hDef⟩
  exact ⟨Fin 4, inferInstance, _, inferInstance, fun _ => 0, hCycle, hPart, hDef⟩

theorem O2 :
    Nonempty Type ∧ (∀ V : Type, Nonempty (SimpleGraph V)) ∧ (∀ V : Type, Nonempty (V → V)) :=
  ⟨⟨Unit⟩, fun _ => ⟨⊥⟩, fun _ => ⟨id⟩⟩

end Spec.TheoremDDeficiencyLeOne

namespace Spec.TheoremDSeven

theorem O1 :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj) (p : V → V),
      Spec.IsCycleUnion G ∧ Spec.IsFourBlockPartition p ∧ Spec.triangleCount G ≤ 7 := by
  rcases Spec.Witnesses.witness_triangle_four with ⟨hCycle, hPart, hTri, _⟩
  exact ⟨Fin 4, inferInstance, _, inferInstance, fun _ => 0, hCycle, hPart, by omega⟩

theorem O2 :
    Nonempty Type ∧ (∀ V : Type, Nonempty (SimpleGraph V)) ∧ (∀ V : Type, Nonempty (V → V)) :=
  ⟨⟨Unit⟩, fun _ => ⟨⊥⟩, fun _ => ⟨id⟩⟩

end Spec.TheoremDSeven

namespace Spec.LemmaA

theorem O1 :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj) (q : V → V),
      Spec.IsOneTriangleLinearForest G ∧ Spec.IsAtMostThreeBlockPartition q := by
  rcases Spec.Witnesses.witness_triangle_plus_path_three with ⟨hForest, hPart, _⟩
  exact ⟨Fin 6, inferInstance, _, inferInstance, fun v => ⟨v.val % 2, by omega⟩, hForest, hPart⟩

theorem O2 :
    Nonempty Type ∧ (∀ V : Type, Nonempty (SimpleGraph V)) ∧ (∀ V : Type, Nonempty (V → V)) :=
  ⟨⟨Unit⟩, fun _ => ⟨⊥⟩, fun _ => ⟨id⟩⟩

end Spec.LemmaA
