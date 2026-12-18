import StrongColoring.Proof.MarkedPath

/-!
# Orders on labelled slots

An ordinary block has three positions, a marked position is one of six.
We split an arbitrary order at the occurrences of a specified ordinary
block. Deleting the three positions leaves a complete smaller order.
-/

namespace Proof.Strands

variable {A : Type}

abbrev Slot (A : Type) := Fin 6 ⊕ (A × Colour)

structure Full (s : List A) (l : List (Slot A)) : Prop where
  nodup : l.Nodup
  marked : ∀ i, Sum.inl i ∈ l
  ordinary : ∀ a i, Sum.inr (a,i) ∈ l ↔ a ∈ s

theorem Full.perm {s : List A} {l r : List (Slot A)} (h : Full s l) (hp : l.Perm r) :
    Full s r :=
  ⟨hp.nodup_iff.mp h.nodup, fun i => hp.mem_iff.mp (h.marked i),
    fun a i => hp.mem_iff.symm.trans (h.ordinary a i)⟩

theorem Full.base {l : List (Slot A)} (h : Full [] l) :
    ∃ t : List (Fin 6), t.Perm (List.finRange 6) ∧ l = t.map Sum.inl := by
  let f : Slot A → Fin 6 := Sum.elim id (fun _ => 0)
  have hf : ∀ x ∈ l, Sum.inl (f x) = x := by
    rintro (i | ⟨a,i⟩) hx
    · rfl
    · exact False.elim (List.not_mem_nil ((h.ordinary a i).mp hx))
  have hd : (l.map f).Nodup := h.nodup.map_on (fun x hx y hy e =>
    (hf x hx).symm.trans ((congrArg Sum.inl e).trans (hf y hy)))
  refine ⟨l.map f, (List.perm_ext_iff_of_nodup hd (List.nodup_finRange _)).mpr ?_, ?_⟩
  · exact fun i => ⟨fun _ => List.mem_finRange _, fun _ =>
      List.mem_map.mpr ⟨.inl i, h.marked i, rfl⟩⟩
  · rw [List.map_map]
    exact (List.map_congr_left (f := Sum.inl ∘ f) (g := id) hf).trans (List.map_id l) |>.symm

variable [DecidableEq A]

def belongs (a : A) : Slot A → Bool
  | .inl _ => false
  | .inr (b, _) => decide (b = a)

private theorem three_of_length {B : Type} {l : List B} (hl : l.length = 3) :
    ∃ x y z, l = [x,y,z] := by
  match l with
  | [x,y,z] => exact ⟨x,y,z,rfl⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at hl

theorem Full.split {l : List (Slot A)} {a : A} {s : List A}
    (h : Full (a :: s) l) (ha : a ∉ s) :
    ∃ (x y z : Colour) (p u v q : List (Slot A)),
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      l = p ++ .inr (a,x) :: (u ++ .inr (a,y) :: (v ++ .inr (a,z) :: q)) ∧
      Full s (p ++ u ++ v ++ q) := by
  let tag : Colour → Slot A := fun i => .inr (a,i)
  let t := l.filter (belongs a)
  have hd : t.Nodup := h.nodup.filter _
  have ht : t.Perm ((List.finRange 3).map tag) := by
    refine (List.perm_ext_iff_of_nodup hd ((List.nodup_finRange _).map
      (show Function.Injective tag by intro i j h; simpa [tag] using h))).mpr ?_
    rintro (i | ⟨b,i⟩)
    · simp [t, tag, belongs]
    · by_cases e : b = a
      · subst b
        simp [t, belongs, tag, h.ordinary, List.mem_finRange]
      · simp [t, belongs, tag, e, Ne.symm e]
  obtain ⟨X, Y, Z, ht'⟩ := three_of_length (l := t) (by simpa using ht.length_eq)
  have aux (w : Slot A) (hw : w ∈ t) : ∃ i, w = tag i := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp (ht.mem_iff.mp hw)
    exact ⟨i, rfl⟩
  obtain ⟨x, rfl⟩ := aux X (by simp [ht'])
  obtain ⟨y, rfl⟩ := aux Y (by simp [ht'])
  obtain ⟨z, rfl⟩ := aux Z (by simp [ht'])
  rw [ht'] at hd
  simp [tag] at hd
  obtain ⟨p, t₁, he, hp, _, ht₁⟩ := List.filter_eq_cons_iff.mp ht'
  obtain ⟨u, t₂, hu, hu', _, ht₂⟩ := List.filter_eq_cons_iff.mp ht₁
  obtain ⟨v, q, hv, hv', _, hq⟩ := List.filter_eq_cons_iff.mp ht₂
  rw [hu, hv] at he
  subst l
  refine ⟨x, y, z, p, u, v, q, hd.1.1, hd.1.2, hd.2, rfl, ?_⟩
  constructor
  · simp only [List.append_assoc]
    exact h.nodup.sublist ((List.Sublist.refl p).append (List.Sublist.cons _
      ((List.Sublist.refl u).append (List.Sublist.cons _
        ((List.Sublist.refl v).append (List.Sublist.cons _ (.refl q)))))))
  · intro i
    simpa [tag, or_assoc] using h.marked i
  · intro b i
    by_cases e : b = a
    · subst b
      have hn (r : List (Slot A)) (hr : ∀ w ∈ r, ¬belongs a w = true) : tag i ∉ r :=
        fun hh => hr _ hh (by simp [tag, belongs])
      have hq' := List.filter_eq_nil_iff.mp hq
      change tag i ∈ _ ↔ _
      simp only [List.mem_append, hn p hp, hn u hu', hn v hv', hn q hq', ha, or_self]
    · simpa [tag, e, or_assoc] using h.ordinary b i

omit [DecidableEq A] in
theorem Full.reorder {s : List A} {p u v q u' v' : List (Slot A)}
    (h : Full s (p ++ u ++ v ++ q)) (hu : u.Perm u') (hv : v.Perm v') :
    Full s (p ++ v' ++ u' ++ q) := by
  simp only [List.append_assoc] at h ⊢
  apply h.perm
  apply List.Perm.append_left
  rw [← List.append_assoc, ← List.append_assoc]
  exact ((hu.append hv).trans List.perm_append_comm).append_right _

end Proof.Strands
