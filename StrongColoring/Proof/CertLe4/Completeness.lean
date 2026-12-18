import StrongColoring.Proof.CertLe4.Descent
import StrongColoring.Proof.CertLe4.Routes00
import StrongColoring.Proof.CertLe4.Routes01
import StrongColoring.Proof.CertLe4.Routes02
import StrongColoring.Proof.CertLe4.Routes03
import StrongColoring.Proof.CertLe4.Routes04
import StrongColoring.Proof.CertLe4.Routes05
import StrongColoring.Proof.CertLe4.Routes06
import StrongColoring.Proof.CertLe4.Routes07
import StrongColoring.Proof.CertLe4.Routes08
import StrongColoring.Proof.CertLe4.Routes09
import StrongColoring.Proof.CertLe4.Routes10
import StrongColoring.Proof.CertLe4.Routes11
import StrongColoring.Proof.CertLe4.Routes12
import StrongColoring.Proof.CertLe4.Routes13
import StrongColoring.Proof.CertLe4.Routes14
import StrongColoring.Proof.CertLe4.Routes15
import StrongColoring.Proof.CertLe4.Routes16
import StrongColoring.Proof.CertLe4.Routes17
import StrongColoring.Proof.CertLe4.Routes18
import StrongColoring.Proof.CertLe4.Routes19

/-!
# Coverage of all balanced starting words
-/

namespace Proof.CertLe4

open Packed

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem stage5_0Checked : Interval (Routed library stage5_0) 0 stage5_0.src.size :=
  route5_0_0

theorem won5 : Kempe.Wins [5] :=
  covered_wins
    (advance (a := stage5_0) (sound _ (by decide)) (by decide) stage5_0Checked
      (clear_covered clear5))

private theorem stage6_0Checked : Interval (Routed library stage6_0) 0 stage6_0.src.size :=
  route6_0_0

theorem won6 : Kempe.Wins [6] :=
  covered_wins
    (advance (a := stage6_0) (sound _ (by decide)) (by decide) stage6_0Checked
      (clear_covered clear6))

private theorem stage55_0Checked : Interval (Routed library stage55_0) 0 stage55_0.src.size :=
  route55_0_0

private theorem stage55_1Checked : Interval (Routed library stage55_1) 0 stage55_1.src.size :=
  (Interval.join
    (Interval.join
      route55_1_0
      route55_1_2)
    (Interval.join
      route55_1_5
      route55_1_7))

theorem won55 : Kempe.Wins [5, 5] :=
  covered_wins
    (advance (a := stage55_0) (sound _ (by decide)) (by decide) stage55_0Checked
      (advance (a := stage55_1) (sound _ (by decide)) (by decide) stage55_1Checked
      (clear_covered clear55)))

private theorem stage7_0Checked : Interval (Routed library stage7_0) 0 stage7_0.src.size :=
  route7_0_0

theorem won7 : Kempe.Wins [7] :=
  covered_wins
    (advance (a := stage7_0) (sound _ (by decide)) (by decide) stage7_0Checked
      (clear_covered clear7))

private theorem stage56_0Checked : Interval (Routed library stage56_0) 0 stage56_0.src.size :=
  route56_0_0

private theorem stage56_1Checked : Interval (Routed library stage56_1) 0 stage56_1.src.size :=
  (Interval.join
    (Interval.join
      route56_1_0
      route56_1_2)
    (Interval.join
      route56_1_5
      route56_1_7))

theorem won56 : Kempe.Wins [5, 6] :=
  covered_wins
    (advance (a := stage56_0) (sound _ (by decide)) (by decide) stage56_0Checked
      (advance (a := stage56_1) (sound _ (by decide)) (by decide) stage56_1Checked
      (clear_covered clear56)))

private theorem stage555_0Checked : Interval (Routed library stage555_0) 0 stage555_0.src.size :=
  route555_0_0

private theorem stage555_1Checked : Interval (Routed library stage555_1) 0 stage555_1.src.size :=
  (Interval.join
    (Interval.join
      route555_1_0
      route555_1_2)
    (Interval.join
      route555_1_5
      (Interval.join
        route555_1_7
        route555_1_9)))

private theorem stage555_2Checked : Interval (Routed library stage555_2) 0 stage555_2.src.size :=
  (Interval.join
    (Interval.join
      (Interval.join
        (Interval.join
          route555_2_0
          route555_2_1)
        (Interval.join
          route555_2_4
          (Interval.join
            route555_2_6
            route555_2_7)))
      (Interval.join
        (Interval.join
          route555_2_10
          (Interval.join
            route555_2_27
            route555_2_29))
        (Interval.join
          route555_2_62
          (Interval.join
            route555_2_84
            route555_2_89))))
    (Interval.join
      (Interval.join
        (Interval.join
          route555_2_104
          (Interval.join
            route555_2_110
            route555_2_112))
        (Interval.join
          route555_2_113
          (Interval.join
            route555_2_116
            route555_2_147)))
      (Interval.join
        (Interval.join
          route555_2_163
          (Interval.join
            route555_2_164
            route555_2_185))
        (Interval.join
          route555_2_218
          (Interval.join
            route555_2_237
            route555_2_257)))))

theorem won555 : Kempe.Wins [5, 5, 5] :=
  covered_wins
    (advance (a := stage555_0) (sound _ (by decide)) (by decide) stage555_0Checked
      (advance (a := stage555_1) (sound _ (by decide)) (by decide) stage555_1Checked
      (advance (a := stage555_2) (sound _ (by decide)) (by decide) stage555_2Checked
      (clear_covered clear555))))

private theorem stage8_0Checked : Interval (Routed library stage8_0) 0 stage8_0.src.size :=
  route8_0_0

theorem won8 : Kempe.Wins [8] :=
  covered_wins
    (advance (a := stage8_0) (sound _ (by decide)) (by decide) stage8_0Checked
      (clear_covered clear8))

private theorem stage57_0Checked : Interval (Routed library stage57_0) 0 stage57_0.src.size :=
  route57_0_0

private theorem stage57_1Checked : Interval (Routed library stage57_1) 0 stage57_1.src.size :=
  (Interval.join
    (Interval.join
      route57_1_0
      route57_1_2)
    (Interval.join
      route57_1_5
      route57_1_7))

theorem won57 : Kempe.Wins [5, 7] :=
  covered_wins
    (advance (a := stage57_0) (sound _ (by decide)) (by decide) stage57_0Checked
      (advance (a := stage57_1) (sound _ (by decide)) (by decide) stage57_1Checked
      (clear_covered clear57)))

private theorem stage66_0Checked : Interval (Routed library stage66_0) 0 stage66_0.src.size :=
  route66_0_0

private theorem stage66_1Checked : Interval (Routed library stage66_1) 0 stage66_1.src.size :=
  (Interval.join
    (Interval.join
      route66_1_0
      (Interval.join
        route66_1_2
        route66_1_8))
    (Interval.join
      (Interval.join
        route66_1_13
        route66_1_16)
      (Interval.join
        route66_1_17
        route66_1_22)))

theorem won66 : Kempe.Wins [6, 6] :=
  covered_wins
    (advance (a := stage66_0) (sound _ (by decide)) (by decide) stage66_0Checked
      (advance (a := stage66_1) (sound _ (by decide)) (by decide) stage66_1Checked
      (clear_covered clear66)))

private theorem stage556_0Checked : Interval (Routed library stage556_0) 0 stage556_0.src.size :=
  route556_0_0

private theorem stage556_1Checked : Interval (Routed library stage556_1) 0 stage556_1.src.size :=
  (Interval.join
    (Interval.join
      route556_1_0
      route556_1_2)
    (Interval.join
      route556_1_5
      (Interval.join
        route556_1_7
        route556_1_9)))

private theorem stage556_2Checked : Interval (Routed library stage556_2) 0 stage556_2.src.size :=
  (Interval.join
    (Interval.join
      (Interval.join
        (Interval.join
          route556_2_0
          route556_2_1)
        (Interval.join
          route556_2_4
          (Interval.join
            route556_2_6
            route556_2_7)))
      (Interval.join
        (Interval.join
          route556_2_10
          (Interval.join
            route556_2_27
            route556_2_29))
        (Interval.join
          route556_2_62
          (Interval.join
            route556_2_84
            route556_2_89))))
    (Interval.join
      (Interval.join
        (Interval.join
          route556_2_104
          (Interval.join
            route556_2_110
            route556_2_112))
        (Interval.join
          route556_2_113
          (Interval.join
            route556_2_116
            route556_2_147)))
      (Interval.join
        (Interval.join
          route556_2_163
          (Interval.join
            route556_2_164
            route556_2_185))
        (Interval.join
          route556_2_218
          (Interval.join
            route556_2_237
            route556_2_257)))))

theorem won556 : Kempe.Wins [5, 5, 6] :=
  covered_wins
    (advance (a := stage556_0) (sound _ (by decide)) (by decide) stage556_0Checked
      (advance (a := stage556_1) (sound _ (by decide)) (by decide) stage556_1Checked
      (advance (a := stage556_2) (sound _ (by decide)) (by decide) stage556_2Checked
      (clear_covered clear556))))

private theorem stage5555_0Checked : Interval (Routed library stage5555_0) 0 stage5555_0.src.size :=
  route5555_0_0

private theorem stage5555_1Checked : Interval (Routed library stage5555_1) 0 stage5555_1.src.size :=
  (Interval.join
    (Interval.join
      route5555_1_0
      (Interval.join
        route5555_1_2
        route5555_1_5))
    (Interval.join
      route5555_1_7
      (Interval.join
        route5555_1_9
        route5555_1_10)))

private theorem stage5555_2Checked : Interval (Routed library stage5555_2) 0 stage5555_2.src.size :=
  (Interval.join
    (Interval.join
      (Interval.join
        (Interval.join
          (Interval.join
            route5555_2_0
            (Interval.join
              route5555_2_1
              route5555_2_4))
          (Interval.join
            route5555_2_6
            (Interval.join
              route5555_2_7
              route5555_2_10)))
        (Interval.join
          (Interval.join
            route5555_2_20
            (Interval.join
              route5555_2_27
              route5555_2_29))
          (Interval.join
            route5555_2_39
            (Interval.join
              route5555_2_49
              route5555_2_59))))
      (Interval.join
        (Interval.join
          (Interval.join
            route5555_2_62
            (Interval.join
              route5555_2_73
              route5555_2_84))
          (Interval.join
            route5555_2_89
            (Interval.join
              route5555_2_104
              route5555_2_110)))
        (Interval.join
          (Interval.join
            route5555_2_113
            (Interval.join
              route5555_2_114
              route5555_2_116))
          (Interval.join
            route5555_2_117
            (Interval.join
              route5555_2_120
              route5555_2_133)))))
    (Interval.join
      (Interval.join
        (Interval.join
          (Interval.join
            route5555_2_146
            (Interval.join
              route5555_2_151
              route5555_2_166))
          (Interval.join
            route5555_2_167
            (Interval.join
              route5555_2_168
              route5555_2_183)))
        (Interval.join
          (Interval.join
            route5555_2_189
            (Interval.join
              route5555_2_204
              route5555_2_219))
          (Interval.join
            route5555_2_222
            (Interval.join
              route5555_2_239
              route5555_2_241))))
      (Interval.join
        (Interval.join
          (Interval.join
            route5555_2_261
            (Interval.join
              route5555_2_281
              route5555_2_284))
          (Interval.join
            route5555_2_285
            (Interval.join
              route5555_2_288
              route5555_2_290)))
        (Interval.join
          (Interval.join
            route5555_2_291
            (Interval.join
              route5555_2_303
              route5555_2_324))
          (Interval.join
            (Interval.join
              route5555_2_331
              route5555_2_353)
            (Interval.join
              route5555_2_373
              route5555_2_385))))))

private theorem stage5555_3Checked : Interval (Routed library stage5555_3) 0 stage5555_3.src.size :=
  (Interval.join
    (Interval.join
      (Interval.join
        (Interval.join
          (Interval.join
            route5555_3_0
            (Interval.join
              route5555_3_2
              route5555_3_3))
          (Interval.join
            (Interval.join
              route5555_3_5
              route5555_3_7)
            (Interval.join
              route5555_3_8
              route5555_3_13)))
        (Interval.join
          (Interval.join
            (Interval.join
              route5555_3_28
              route5555_3_34)
            (Interval.join
              route5555_3_99
              route5555_3_141))
          (Interval.join
            (Interval.join
              route5555_3_150
              route5555_3_210)
            (Interval.join
              route5555_3_326
              route5555_3_373))))
      (Interval.join
        (Interval.join
          (Interval.join
            route5555_3_376
            (Interval.join
              route5555_3_383
              route5555_3_409))
          (Interval.join
            (Interval.join
              route5555_3_428
              route5555_3_544)
            (Interval.join
              route5555_3_654
              route5555_3_675)))
        (Interval.join
          (Interval.join
            (Interval.join
              route5555_3_841
              route5555_3_925)
            (Interval.join
              route5555_3_1091
              route5555_3_1257))
          (Interval.join
            (Interval.join
              route5555_3_1340
              route5555_3_1515)
            (Interval.join
              route5555_3_1523
              route5555_3_1633)))))
    (Interval.join
      (Interval.join
        (Interval.join
          (Interval.join
            route5555_3_1883
            (Interval.join
              route5555_3_1975
              route5555_3_2295))
          (Interval.join
            (Interval.join
              route5555_3_2303
              route5555_3_2397)
            (Interval.join
              route5555_3_2399
              route5555_3_2409)))
        (Interval.join
          (Interval.join
            (Interval.join
              route5555_3_2424
              route5555_3_2512)
            (Interval.join
              route5555_3_2590
              route5555_3_2632))
          (Interval.join
            (Interval.join
              route5555_3_2882
              route5555_3_2888)
            (Interval.join
              route5555_3_3138
              route5555_3_3279))))
      (Interval.join
        (Interval.join
          (Interval.join
            (Interval.join
              route5555_3_3461
              route5555_3_3479)
            (Interval.join
              route5555_3_3697
              route5555_3_3947))
          (Interval.join
            (Interval.join
              route5555_3_4197
              route5555_3_4361)
            (Interval.join
              route5555_3_4681
              route5555_3_4981)))
        (Interval.join
          (Interval.join
            (Interval.join
              route5555_3_5155
              route5555_3_5222)
            (Interval.join
              route5555_3_5542
              route5555_3_5549))
          (Interval.join
            (Interval.join
              route5555_3_5869
              route5555_3_6161)
            (Interval.join
              route5555_3_6481
              route5555_3_6518))))))

theorem won5555 : Kempe.Wins [5, 5, 5, 5] :=
  covered_wins
    (advance (a := stage5555_0) (sound _ (by decide)) (by decide) stage5555_0Checked
      (advance (a := stage5555_1) (sound _ (by decide)) (by decide) stage5555_1Checked
      (advance (a := stage5555_2) (sound _ (by decide)) (by decide) stage5555_2Checked
      (advance (a := stage5555_3) (sound _ (by decide)) (by decide) stage5555_3Checked
      (clear_covered clear5555)))))


end Proof.CertLe4
