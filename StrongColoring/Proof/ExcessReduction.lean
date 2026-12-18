import StrongColoring.Proof.Cut
import StrongColoring.Proof.KempeCertLe4

/-!
# The induction step for Hall deficiency at least two
-/

namespace Proof.ExcessReduction

theorem ExcessReductionStep : Conditional.ExcessReductionStep :=
  reduce KempeCertLe4.LemmaCLeFour

end Proof.ExcessReduction
