import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Set.Card

/-!
# Strong Colouring Definitions

Shared definitions for the strong colouring problem for maximum degree `2`:
disjoint unions of cycles and isolated vertices combined with disjoint unions
of `4`-cliques, together with the auxiliary linear-forest-plus-triangle
`3`-colouring formulation.
-/

namespace Spec

open SimpleGraph

/-- The disjoint union of cliques whose vertex sets are the fibres of `p`. -/
def cliquesOf {V ι : Type*} (p : V → ι) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v => p u = p v

/-- Every vertex of `G` has degree `0` or `2`, so `G` is a finite disjoint union of simple cycles
and isolated vertices. -/
def IsCycleUnion {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v, G.degree v = 0 ∨ G.degree v = 2

/-- Every fibre of `p` has cardinality `4`, so `cliquesOf p` is a disjoint union of copies of
`K_4`. -/
def IsFourBlockPartition {V : Type*} (p : V → V) : Prop :=
  ∀ v, {w | p w = p v}.ncard = 4

/-- A connected component `C` of `G` is a triangle component if its vertex set has cardinality `3`
and every two distinct vertices in `C` are adjacent. -/
def IsTriangleComponent {V : Type*} (G : SimpleGraph V) (C : G.ConnectedComponent) : Prop :=
  {v : V | G.connectedComponentMk v = C}.ncard = 3 ∧
  ∀ u v, G.connectedComponentMk u = C → G.connectedComponentMk v = C → u ≠ v → G.Adj u v

/-- The number of triangle components of `G`. -/
noncomputable def triangleCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  {C : G.ConnectedComponent | IsTriangleComponent G C}.ncard

/-- A connected component `C` of `G` is a cycle component (as opposed to an isolated vertex in a
cycle union) if its vertex set has at least `3` vertices. -/
def IsCycleComponent {V : Type*} (G : SimpleGraph V) (C : G.ConnectedComponent) : Prop :=
  3 ≤ {v : V | G.connectedComponentMk v = C}.ncard

/-- The bipartite incidence graph between cycle components of `G` and blocks of `p` has Hall
deficiency at most `1`: every set `S` of cycle components meets at least `|S| - 1` distinct
blocks. -/
def CycleBlockHallDeficiencyLeOne {V : Type*} (G : SimpleGraph V) (p : V → V) : Prop :=
  ∀ S : Set G.ConnectedComponent,
    (∀ C ∈ S, IsCycleComponent G C) →
    S.ncard ≤ {b : V | ∃ v : V, G.connectedComponentMk v ∈ S ∧ p v = b}.ncard + 1

/-- A finite graph `G` of maximum degree at most `2` whose `2`-regular components are all
triangles, with at most one triangle component in total (i.e. at most one base triangle plus an
arbitrary finite linear forest of disjoint paths and isolated vertices). -/
def IsOneTriangleLinearForest {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Prop :=
  (∀ v, G.degree v ≤ 2) ∧
  (∀ C : G.ConnectedComponent,
    (∀ v, G.connectedComponentMk v = C → G.degree v = 2) → IsTriangleComponent G C) ∧
  triangleCount G ≤ 1

/-- Every fibre of `q` has cardinality at most `3`, so `cliquesOf q` is a disjoint union of
cliques of size at most `3`. -/
def IsAtMostThreeBlockPartition {V : Type*} (q : V → V) : Prop :=
  ∀ v, {w | q w = q v}.ncard ≤ 3

end Spec
