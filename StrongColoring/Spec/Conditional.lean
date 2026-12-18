import StrongColoring.Spec.Headlines

/-!
# Conditional Statements and Assembly Contracts

Unfolded equivalence with the canonical strong colouring signature (restricted
to at most `12` triangle components) and explicit-argument conditional assembly
theorems linking the modular proof DAG to the frozen headlines.
-/

namespace Conditional

open SimpleGraph

/-- Verbatim unfolded strong colouring statement restricted to at most `12` triangle components. -/
def UnfoldedTheoremDTwelve : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → V),
    (∀ v, G.degree v = 0 ∨ G.degree v = 2) →
    (∀ v, {w | p w = p v}.ncard = 4) →
    Spec.triangleCount G ≤ 12 →
    (G ⊔ Spec.cliquesOf p).Colorable 4

/-- `Spec.TheoremDTwelve` is definitionally equivalent to `UnfoldedTheoremDTwelve`. -/
theorem theoremDTwelve_iff_unfolded : Spec.TheoremDTwelve ↔ UnfoldedTheoremDTwelve :=
  Iff.rfl

/-- `Spec.TheoremDTwelve` implies the unfolded strong colouring statement for at most `12`
triangle components. -/
theorem theoremDTwelve_implies_unfolded : Spec.TheoremDTwelve → UnfoldedTheoremDTwelve :=
  fun h => h

/-- Number of cycle components of `G`. -/
noncomputable def cycleCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  {C : G.ConnectedComponent | Spec.IsCycleComponent G C}.ncard

/-- Counting obligation (`P1`/`P6`): under `IsCycleUnion` and `IsFourBlockPartition`, having at
most `7` triangle components forces cycle-to-block Hall deficiency at most `1`. -/
def SevenTrianglesImpliesDeficiencyLeOne : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → V),
    Spec.IsCycleUnion G →
    Spec.IsFourBlockPartition p →
    Spec.triangleCount G ≤ 7 →
    Spec.CycleBlockHallDeficiencyLeOne G p

/-- Inductive reduction contract (`P9`): when cycle-to-block Hall deficiency is at least `2` and
there are at most `12` triangles, minimal deficiency-`2` decomposition (`e + r = t - 8 ≤ 4`)
reduces `4`-colourability to strictly fewer cycle components. -/
def ExcessReductionStep : Prop :=
  ∀ (n : ℕ),
    (∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (q : W → W),
      Spec.IsCycleUnion H →
      Spec.IsFourBlockPartition q →
      Spec.triangleCount H ≤ 12 →
      cycleCount H < n →
      (H ⊔ Spec.cliquesOf q).Colorable 4) →
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → V),
      Spec.IsCycleUnion G →
      Spec.IsFourBlockPartition p →
      Spec.triangleCount G ≤ 12 →
      cycleCount G = n →
      ¬ Spec.CycleBlockHallDeficiencyLeOne G p →
      (G ⊔ Spec.cliquesOf p).Colorable 4

/-- Conditional assembly of `Spec.TheoremDSeven` from `Spec.TheoremDDeficiencyLeOne` and the
`7`-triangle Hall deficiency counting lemma. -/
def AssemblyTheoremDSeven : Prop :=
  Spec.TheoremDDeficiencyLeOne →
  SevenTrianglesImpliesDeficiencyLeOne →
  Spec.TheoremDSeven

/-- Proof of `AssemblyTheoremDSeven` from explicit child arguments. -/
theorem assemblyTheoremDSeven : AssemblyTheoremDSeven := by
  intro hDef1 hSeven V _ G _ p hCycle hPart hTri
  exact hDef1 V G p hCycle hPart (hSeven V G p hCycle hPart hTri)

/-- Conditional assembly of `Spec.TheoremDTwelve` by strong induction on `cycleCount G`, combining
the Hall deficiency `≤ 1` branch (`P6`) and the minimal deficiency `≥ 2` reduction (`P9`). -/
def AssemblyTheoremDTwelve : Prop :=
  Spec.TheoremDDeficiencyLeOne →
  ExcessReductionStep →
  Spec.TheoremDTwelve

/-- Proof of `AssemblyTheoremDTwelve` from explicit child arguments. -/
theorem assemblyTheoremDTwelve : AssemblyTheoremDTwelve := by
  intro hDef1 hRed V _ G _ p hCycle hPart hTri
  have hInd :
      ∀ n : ℕ,
        ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (q : W → W),
          Spec.IsCycleUnion H →
          Spec.IsFourBlockPartition q →
          Spec.triangleCount H ≤ 12 →
          cycleCount H = n →
          (H ⊔ Spec.cliquesOf q).Colorable 4 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W _ H _ q hC hP hT hN
      by_cases hD : Spec.CycleBlockHallDeficiencyLeOne H q
      · exact hDef1 W H q hC hP hD
      · exact hRed n
          (fun W' _ H' _ q' hC' hP' hT' hlt =>
            ih (cycleCount H') hlt W' H' q' hC' hP' hT' rfl)
          W H q hC hP hT hN hD
  exact hInd (cycleCount G) V G p hCycle hPart hTri rfl

/-- End-to-end conditional assembly of all four frozen headlines (`P11`). -/
def AssemblyAllHeadlines : Prop :=
  Spec.LemmaA →
  Spec.TheoremDDeficiencyLeOne →
  SevenTrianglesImpliesDeficiencyLeOne →
  ExcessReductionStep →
  Spec.LemmaA ∧ Spec.TheoremDDeficiencyLeOne ∧ Spec.TheoremDSeven ∧ Spec.TheoremDTwelve

/-- Proof of `AssemblyAllHeadlines` from explicit child arguments. -/
theorem assemblyAllHeadlines : AssemblyAllHeadlines :=
  fun hA hDef1 hSeven hRed =>
    ⟨hA, hDef1, assemblyTheoremDSeven hDef1 hSeven, assemblyTheoremDTwelve hDef1 hRed⟩

end Conditional
