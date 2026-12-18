import StrongColoring.Proof.CertLe4.Polygon5
import StrongColoring.Proof.CertLe4.Polygon6
import StrongColoring.Proof.CertLe4.Polygon7
import StrongColoring.Proof.CertLe4.Polygon8

/-!
# The four verified catalogues
-/

namespace Proof.CertLe4

open Packed

def library : Library := fun n =>
  if n = 5 then polygon5.book else if n = 6 then polygon6.book
  else if n = 7 then polygon7.book else polygon8.book

theorem verified (n : ℕ) (h : 5 ≤ n ∧ n ≤ 8) : Verified n (library n) := by
  have he : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases he with rfl | rfl | rfl | rfl
  · exact polygon5_verified
  · exact polygon6_verified
  · exact polygon7_verified
  · exact polygon8_verified

theorem sound (s : List ℕ) (h : s.all (fun n => 5 ≤ n && n ≤ 8) = true) : Sound library s := by
  intro n hn
  apply verified
  simpa using List.all_eq_true.mp h n hn

end Proof.CertLe4
