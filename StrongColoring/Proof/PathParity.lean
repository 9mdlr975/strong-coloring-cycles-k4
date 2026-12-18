import StrongColoring.Proof.SlotOrder
import Mathlib.Data.Fintype.Sum

/-!
# Odd parity for arbitrary paths

We sum over the six possible orders of each ordinary triple. The recursion
uses the first block label in a list, independently of where its three
positions occur on the path. The base of this induction is the marked
six-position parity formula.
-/

namespace Proof.Strands

variable {A : Type}

def assign (f : A → ℕ) (j : ℕ) : Slot A → Colour
  | .inl i => marked j i
  | .inr (a,i) => triple (f a) i

def segment (l : List (Slot A)) (f : A → ℕ) (j : ℕ) := read (l.map (assign f j))

def weight (l : List (Slot A)) (f : A → ℕ) : ZMod 2 :=
  ∑ j ∈ Finset.range 8, value (segment l f j)

variable [DecidableEq A]

def tally : List A → ((A → ℕ) → ZMod 2) → ZMod 2
  | [], w => w (fun _ => 0)
  | a :: s, w => tally s (fun f => ∑ i ∈ Finset.range 6, w (Function.update f a i))

theorem tally_add (s : List A) (w u : (A → ℕ) → ZMod 2) :
    tally s (fun f => w f + u f) = tally s w + tally s u := by
  induction s generalizing w u with
  | nil => rfl
  | cons a s ih =>
    simp only [tally, Finset.sum_add_distrib]
    exact ih _ _

theorem tally_exists {s : List A} {w : (A → ℕ) → ZMod 2} (h : tally s w ≠ 0) :
    ∃ f, w f ≠ 0 := by
  induction s generalizing w with
  | nil => exact ⟨_, h⟩
  | cons a s ih =>
    rw [tally] at h
    obtain ⟨f, hf⟩ := ih h
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
    exact ⟨_, hi⟩

private theorem remove_update {a : A} (j d : ℕ) (f : A → ℕ) (p : List (Slot A))
    (hn : ∀ i, Sum.inr (a,i) ∉ p) :
    segment p (Function.update f a d) j = segment p f j := by
  unfold segment
  congr 1
  refine List.map_congr_left ?_
  rintro (i | ⟨b,i⟩) hi
  · rfl
  · have h : b ≠ a := by intro he; subst b; exact hn i hi
    simp [assign, h]

omit [DecidableEq A] in
theorem segment_append (l r : List (Slot A)) (f : A → ℕ) (j : ℕ) :
    segment (l ++ r) f j = join (segment l f j) (segment r f j) := by
  simp only [segment, List.map_append, read_append]

omit [DecidableEq A] in
theorem segment_reverse (l : List (Slot A)) (f : A → ℕ) (j : ℕ) :
    segment l.reverse f j = flip (segment l f j) := by
  simp only [segment, List.map_reverse, read_reverse]

omit [DecidableEq A] in
theorem segment_cons (x : Slot A) (l : List (Slot A)) (f : A → ℕ) (j : ℕ) :
    segment (x :: l) f j = join (point (assign f j x)) (segment l f j) := rfl

theorem remove_triple {a : A} {s : List A} (ha : a ∉ s)
    (x y z : Colour) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (p u v q : List (Slot A)) (h : Full s (p ++ u ++ v ++ q)) (f : A → ℕ) :
    ∑ d ∈ Finset.range 6,
      weight (p ++ .inr (a,x) :: (u ++ .inr (a,y) :: (v ++ .inr (a,z) :: q)))
        (Function.update f a d) =
    weight (p ++ v ++ u.reverse ++ q) f +
    weight (p ++ v.reverse ++ u ++ q) f +
    weight (p ++ v.reverse ++ u.reverse ++ q) f := by
  have hm (i : Colour) : Sum.inr (a,i) ∉ p ++ u ++ v ++ q :=
    fun hi => ha ((h.ordinary a i).mp hi)
  simp only [List.mem_append, not_or] at hm
  unfold weight
  rw [Finset.sum_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  have ht (d : ℕ) :
      segment (p ++ .inr (a,x) :: (u ++ .inr (a,y) :: (v ++ .inr (a,z) :: q)))
        (Function.update f a d) j =
      join (segment p f j) (join (thread x y z (segment u f j) (segment v f j) d)
        (segment q f j)) := by
    simp only [segment_append, segment_cons, assign, Function.update_self,
      remove_update j d f p (fun i => (hm i).1.1.1),
      remove_update j d f u (fun i => (hm i).1.1.2),
      remove_update j d f v (fun i => (hm i).1.2),
      remove_update j d f q (fun i => (hm i).2), thread, join_assoc]
  simp only [ht]
  rw [reconnect x y z hxy hxz hyz]
  simp only [segment_append, segment_reverse, join_assoc]

theorem odd_path (s : List A) (hs : s.Nodup) (l : List (Slot A)) (hl : Full s l) :
    tally s (weight l) = 1 := by
  induction s generalizing l with
  | nil =>
    obtain ⟨t, ht, rfl⟩ := hl.base
    unfold tally weight segment
    simp only [List.map_map]
    exact marked_parity t ht
  | cons a s ih =>
    obtain ⟨ha, hs⟩ := List.nodup_cons.mp hs
    obtain ⟨x, y, z, p, u, v, q, hxy, hxz, hyz, rfl, h⟩ := hl.split ha
    rw [tally, funext (remove_triple ha x y z hxy hxz hyz p u v q h),
      tally_add, tally_add,
      ih hs _ (h.reorder (List.reverse_perm u).symm (.refl v)),
      ih hs _ (h.reorder (.refl u) (List.reverse_perm v).symm),
      ih hs _ (h.reorder (List.reverse_perm u).symm (List.reverse_perm v).symm)]
    decide

/-- Missing slots are appended at the end. Restricting to the initial path
removes the extra constraints and keeps all the original adjacencies. -/
theorem colour_slots [Fintype A] (l : List (Slot A)) (hl : l.Nodup) :
    ∃ (f : A → ℕ) (j : ℕ), j < 8 ∧ l.IsChain (fun x y => assign f j x ≠ assign f j y) := by
  let r := (Finset.univ \ l.toFinset).toList
  have hr (x) : x ∈ r ↔ x ∉ l := by simp [r]
  have hf : Full Finset.univ.toList (l ++ r) := by
    constructor
    · refine List.nodup_append.mpr ⟨hl, Finset.nodup_toList _, ?_⟩
      rintro x hx _ hy rfl
      exact (hr x).mp hy hx
    · intro i
      rw [List.mem_append, hr]
      exact Classical.em _
    · intro a i
      rw [List.mem_append, hr]
      simp
      exact Classical.em _
  obtain ⟨f, he⟩ := tally_exists (ne_of_eq_of_ne (odd_path _ (Finset.nodup_toList _) _ hf)
    (by decide))
  obtain ⟨j, hj, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  have hn : read ((l ++ r).map (assign f j)) ≠ none :=
    fun ee => h (by unfold segment; rw [ee]; rfl)
  refine ⟨f, j, Finset.mem_range.mp hj, ?_⟩
  exact ((List.isChain_map _).mp (read_proper _ hn)).left_of_append

end Proof.Strands
