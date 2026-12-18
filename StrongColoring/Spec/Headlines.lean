import StrongColoring.Spec.Defs

/-!
# Strong Colouring Headlines

Closed headline propositions for strong `4`-colourability of cycle unions with
disjoint `4`-cliques (at most `12` triangles, Hall deficiency at most `1`, and
at most `7` triangles) together with the `3`-colourability lemma for at most
one triangle plus a finite linear forest.
-/

namespace Spec

open SimpleGraph

/-- Every finite disjoint union of cycles and isolated vertices with at most `12` triangle
components, together with a partition into `4`-cliques, is `4`-colourable. -/
def TheoremDTwelve : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → V),
    IsCycleUnion G →
    IsFourBlockPartition p →
    triangleCount G ≤ 12 →
    (G ⊔ cliquesOf p).Colorable 4

/-- Every finite disjoint union of cycles and isolated vertices with cycle-to-block Hall
deficiency at most `1` (with arbitrarily many triangles), together with a partition into
`4`-cliques, is `4`-colourable. -/
def TheoremDDeficiencyLeOne : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → V),
    IsCycleUnion G →
    IsFourBlockPartition p →
    CycleBlockHallDeficiencyLeOne G p →
    (G ⊔ cliquesOf p).Colorable 4

/-- Every finite disjoint union of cycles and isolated vertices with at most `7` triangle
components, together with a partition into `4`-cliques, is `4`-colourable. -/
def TheoremDSeven : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → V),
    IsCycleUnion G →
    IsFourBlockPartition p →
    triangleCount G ≤ 7 →
    (G ⊔ cliquesOf p).Colorable 4

/-- Every finite graph consisting of at most one triangle component and disjoint paths and
isolated vertices, together with a partition into cliques of size at most `3`, is
`3`-colourable. -/
def LemmaA : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (q : V → V),
    IsOneTriangleLinearForest G →
    IsAtMostThreeBlockPartition q →
    (G ⊔ cliquesOf q).Colorable 3

end Spec
