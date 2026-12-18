import StrongColoring.Proof.CertLe4.ShortSteps
import StrongColoring.Proof.CertLe4.Steps555_0
import StrongColoring.Proof.CertLe4.Steps555_1
import StrongColoring.Proof.CertLe4.Steps556_0
import StrongColoring.Proof.CertLe4.Steps556_1
import StrongColoring.Proof.CertLe4.Steps556_2
import StrongColoring.Proof.CertLe4.Steps5555_0
import StrongColoring.Proof.CertLe4.Steps5555_1
import StrongColoring.Proof.CertLe4.Steps5555_2
import StrongColoring.Proof.CertLe4.Steps5555_3
import StrongColoring.Proof.CertLe4.Steps5555_4
import StrongColoring.Proof.CertLe4.Steps5555_5
import StrongColoring.Proof.CertLe4.Steps5555_6
import StrongColoring.Proof.CertLe4.Steps5555_7
import StrongColoring.Proof.CertLe4.Steps5555_8

/-!
# Verified descent for the eleven nonempty shapes
-/

namespace Proof.CertLe4

open Packed

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem clear5 : Clear [5] table5 :=
  SoundnessAndEvaluator
    (Interval.join
      initial5
      ranks5_1)

theorem clear6 : Clear [6] table6 :=
  SoundnessAndEvaluator
    (Interval.join
      initial6
      ranks6_4)

theorem clear55 : Clear [5, 5] table55 :=
  SoundnessAndEvaluator
    (Interval.join
      initial55
      ranks55_7)

theorem clear7 : Clear [7] table7 :=
  SoundnessAndEvaluator
    (Interval.join
      initial7
      ranks7_4)

theorem clear56 : Clear [5, 6] table56 :=
  SoundnessAndEvaluator
    (Interval.join
      initial56
      ranks56_21)

theorem clear555 : Clear [5, 5, 5] table555 :=
  SoundnessAndEvaluator
    (Interval.join
      initial555
      (Interval.join
        ranks555_21
        ranks555_809))

theorem clear8 : Clear [8] table8 :=
  SoundnessAndEvaluator
    (Interval.join
      initial8
      ranks8_7)

theorem clear57 : Clear [5, 7] table57 :=
  SoundnessAndEvaluator
    (Interval.join
      initial57
      ranks57_12)

theorem clear66 : Clear [6, 6] table66 :=
  SoundnessAndEvaluator
    (Interval.join
      initial66
      ranks66_17)

theorem clear556 : Clear [5, 5, 6] table556 :=
  SoundnessAndEvaluator
    (Interval.join
      (Interval.join
        initial556
        ranks556_56)
      (Interval.join
        ranks556_741
        ranks556_1613))

theorem clear5555 : Clear [5, 5, 5, 5] table5555 :=
  SoundnessAndEvaluator
    (Interval.join
      (Interval.join
        (Interval.join
          initial5555
          ranks5555_28)
        (Interval.join
          ranks5555_380
          (Interval.join
            ranks5555_765
            ranks5555_1213)))
      (Interval.join
        (Interval.join
          ranks5555_1697
          ranks5555_2314)
        (Interval.join
          ranks5555_2947
          (Interval.join
            ranks5555_3660
            ranks5555_4410))))


end Proof.CertLe4
