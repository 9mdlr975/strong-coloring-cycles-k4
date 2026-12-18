import StrongColoring.Proof.Strands
import Mathlib.Data.List.FinRange

/-!
# The open path through the marked positions

The six positions may occur in any order. The two ends are 6 and 7.
Every slot lies on the path starting at 6, so no nonempty subset is closed.
-/

namespace Proof.Strands

open Wiring ParityCert

def marked (j : ℕ) (x : Fin 6) : Colour :=
  ⟨paint .marked j x, Nat.mod_lt _ (by decide)⟩

def along (u : ℕ) : List (Fin 6) → Wires
  | [] => [(u, 7)]
  | x :: l => (u, x.val) :: along x.val l

theorem along_legs (l : List (Fin 6)) (hl : l.Perm (List.finRange 6)) :
    (ends (along 6 l)).Perm (legs .marked) := by
  let f := fun x : Fin 6 => [x.val,x.val]
  have h (t : List (Fin 6)) (u : ℕ) : ends (along u t) = u :: (t.flatMap f ++ [7]) := by
    induction t generalizing u with
    | nil => rfl
    | cons x t ih => rw [along, ends_cons, ih]; rfl
  rw [h]
  exact (List.Perm.cons 6 ((hl.flatMap_right f).append_right [7])).trans
    (List.perm_middle (l₁ := (List.finRange 6).flatMap f) (l₂ := [7])).symm

theorem along_open (l : List (Fin 6)) (hl : l.Perm (List.finRange 6)) :
    ¬HasClosed .marked (along 6 l) := by
  rintro ⟨s, hs, ht, he⟩
  change s < 2 ^ 6 at ht
  have aux (t : List (Fin 6)) (u : ℕ) (hu : s.testBit u = false)
      (h : ∀ e ∈ along u t, s.testBit e.1 = s.testBit e.2) :
      ∀ x ∈ t, s.testBit x.val = false := by
    induction t generalizing u with
    | nil => simp
    | cons x t ih =>
      have hx : s.testBit x.val = false := (h (u, x.val) List.mem_cons_self).symm.trans hu
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact ih x.val hx (fun e he => h e (List.mem_cons_of_mem _ he)) y hy
  suffices s = 0 by omega
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  by_cases hi : i < 6
  · exact aux l 6 (Nat.testBit_lt_two_pow ht) he ⟨i,hi⟩
      (hl.mem_iff.mpr (List.mem_finRange _))
  · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le ht (Nat.pow_le_pow_right (by decide) (by omega)))

private def finish : Strand → Bool → Bool
  | some (some (_, y)), b => right y b
  | _, _ => false

private def endpoint : Strand → Bool → Bool
  | some (some (x,y)), b => left x b && right y b
  | some none, b => !b
  | none, _ => false

private theorem finish_join : ∀ (x y : Colour) (s : Strand) (b : Bool),
    finish (join (point x) (join (point y) s)) b =
    ((x != y) && finish (join (point y) s) b) := by decide +kernel

private theorem endpoint_join : ∀ (x : Colour) (s : Strand) (b : Bool),
    endpoint (join (point x) s) b = (left x b && finish (join (point x) s) b) := by
  decide +kernel

private theorem endpoint_value : ∀ s : Strand,
    bit (endpoint s false) + bit (endpoint s true) = value s := by decide +kernel

private theorem along_term (i : ℕ) (hi : i < 16) (l : List (Fin 6)) :
    survives .marked (along 6 l) i = endpoint (read (l.map (marked (i % 8)))) (decide (8 ≤ i)) := by
  let j := i % 8
  let b := decide (8 ≤ i)
  have hj : i % 8 < 8 := Nat.mod_lt _ (by decide)
  have edge (x y : Fin 6) :
      test .marked (min x.val y.val) (max x.val y.val) i = (marked j x != marked j y) := by
    have hmax : max x.val y.val < 6 := max_lt x.isLt y.isLt
    rw [Bool.eq_iff_iff]
    simp only [test, hi, hj, Group.choices, Group.size, hmax, ↓reduceIte,
      decide_true, Bool.true_and, bne_iff_ne]
    have he : marked j x = marked j y ↔ paint .marked j x = paint .marked j y :=
      ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
    rcases le_total x.val y.val with h | h
    · rw [min_eq_left h, max_eq_right h]
      exact not_congr he.symm
    · rw [min_eq_right h, max_eq_left h]
      exact not_congr (eq_comm.trans he.symm)
  have aux (t : List (Fin 6)) (u : Fin 6) :
      survives .marked (along u.val t) i = finish (read ((u :: t).map (marked j))) b := by
    induction t generalizing u with
    | nil =>
      have hu : u.val < 6 := u.isLt
      simp [along, survives, test, hi, Group.size, Group.choices, hj,
        min_eq_left (show u.val ≤ 7 by omega), max_eq_right (show u.val ≤ 7 by omega),
        hu, not_le.mpr hu, read, point, span, finish, b, marked, j]
    | cons x t ih =>
      rw [along]
      change (test .marked (min u.val x.val) (max u.val x.val) i &&
        survives .marked (along x.val t) i) = _
      rw [edge, ih]
      simp only [List.map_cons, read, finish_join]
  cases l with
  | nil => simp [along, survives, test, hi, Group.size, Group.choices, hj, read, wire, endpoint]
  | cons x l =>
    rw [along]
    change (test .marked (min 6 x.val) (max 6 x.val) i &&
      survives .marked (along x.val l) i) = _
    rw [aux]
    have hx : x.val < 6 := x.isLt
    simp [test, hi, Group.size, Group.choices, hj,
      not_le.mpr hx, read, endpoint_join, j, b, marked]

theorem marked_parity (l : List (Fin 6)) (hl : l.Perm (List.finRange 6)) :
    ∑ j ∈ Finset.range 8, value (read (l.map (marked j))) = 1 := by
  classical
  have h := SixLegParityCertificates .marked (along 6 l) (along_legs l hl)
  rw [ite_eq_right (along_open l hl)] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl ?_
  intro j hj
  replace hj := Finset.mem_range.mp hj
  rw [along_term j (by omega), along_term (8+j) (by omega), Nat.add_mod_left,
    Nat.mod_eq_of_lt hj, decide_eq_false (show ¬8 ≤ j by omega), decide_eq_true (by omega),
    endpoint_value]

end Proof.Strands
