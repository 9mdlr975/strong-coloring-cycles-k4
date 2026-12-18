import StrongColoring.Proof.Planes

/-!
# Equivalence of cycle presentations

A replacement is valid in an arbitrary surrounding list. It preserves both
the underlying multiset of colours and the existence of an obstruction.
Each ring is replaced by a representative of its dihedral orbit, then the
tags are sorted. No completeness or minimality of a chosen normal form is
assumed. Only checked replacements are used.
-/

namespace Proof.Packed

open Kempe

structure Recode (u v : Rings Colour) : Prop where
  perm : u.flatten.Perm v.flatten
  iff : ∀ w, Obstruction (u ++ w) ↔ Obstruction (v ++ w)

variable {a b c d : Rings Colour}

theorem Recode.refl (a : Rings Colour) : Recode a a := ⟨.refl _, fun _ => Iff.rfl⟩

theorem Recode.symm (h : Recode a b) : Recode b a :=
  ⟨h.perm.symm, fun w => (h.iff w).symm⟩

theorem Recode.trans (h : Recode a b) (g : Recode b c) : Recode a c :=
  ⟨h.perm.trans g.perm, fun w => (h.iff w).trans (g.iff w)⟩

theorem Recode.whole (h : Recode a b) : Obstruction a ↔ Obstruction b := by
  simpa using h.iff []

theorem reorder (h : a.Perm b) : Recode a b :=
  ⟨h.flatten, fun w => ⟨fun e => e.perm (h.append_right w),
    fun e => e.perm (h.symm.append_right w)⟩⟩

theorem Recode.append_right (h : Recode a b) (c : Rings Colour) :
    Recode (a ++ c) (b ++ c) := by
  constructor
  · rw [List.flatten_append,List.flatten_append]; exact h.perm.append_right _
  · intro w
    rw [List.append_assoc, List.append_assoc]
    exact h.iff _

theorem Recode.append_left (h : Recode a b) (c : Rings Colour) :
    Recode (c ++ a) (c ++ b) :=
  (reorder List.perm_append_comm).trans ((h.append_right _).trans (reorder List.perm_append_comm))

theorem Recode.append (h : Recode a b) (g : Recode c d) :
    Recode (a ++ c) (b ++ d) :=
  (h.append_right c).trans (g.append_left b)

theorem rotate (u v : List Colour) : Recode [u ++ v] [v ++ u] := by
  constructor
  · simpa using (List.perm_append_comm (l₁ := u) (l₂ := v))
  · exact fun _ => ⟨Obstruction.swap, Obstruction.swap⟩

theorem mirror (u : List Colour) : Recode [u] [u.reverse] := by
  constructor
  · simp
  · exact fun _ => ⟨Obstruction.reverse, fun h => by simpa using h.reverse⟩

theorem Recode.within {n : ℕ} (h : Recode a b) (hw : Within n a) : Within n b := by
  intro i
  rw [← h.perm.count_eq i]
  exact hw i

theorem within_palette {n : ℕ} (h : Within n a) (π : Colour → Colour)
    (hi : Function.Injective π) : Within n (draw π a) := by
  intro i
  obtain ⟨j,rfl⟩ := (Fintype.bijective_iff_injective_and_card π).mpr ⟨hi,rfl⟩ |>.2 i
  rw [draw_flatten, List.count_map_of_injective _ _ hi]
  exact h j

/-- Integer indices for the cycle representatives of one length. -/
structure Catalogue where
  size : ℕ
  rep : ℕ → ℕ
  index : ℕ → ℕ

structure Verified (n : ℕ) (b : Catalogue) : Prop where
  short : n < 16
  bound : ∀ w, w < 2^(2*n) → b.index w < b.size
  same : ∀ w, w < 2^(2*n) → Recode [digits n w] [digits n (b.rep (b.index w))]

abbrev Library := ℕ → Catalogue

def Sound (lib : Library) (s : List ℕ) : Prop := ∀ n ∈ s, Verified n (lib n)

def place (i : ℕ) : List ℕ → List ℕ
  | [] => [i]
  | j :: t => if i ≤ j then i :: j :: t else j :: place i t

theorem place_perm (i : ℕ) (l : List ℕ) : (i :: l).Perm (place i l) := by
  induction l with
  | nil => exact .refl _
  | cons j t ih =>
    rw [place]
    split
    · exact .refl _
    · exact (List.Perm.swap j i t).trans (ih.cons _)

/-- Tags include the length, so that collisions between different lengths
are impossible. Sorting need only preserve the multiset of tags. -/
def tags (lib : Library) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | n :: t, w =>
    place (16 * (lib n).index (cut (2*n) w) + n) (tags lib t (w >>> (2*n)))

def decodeTag (lib : Library) (x : ℕ) :=
  digits (x % 16) ((lib (x % 16)).rep (x / 16))

theorem decodeTag_eq (lib : Library) {n : ℕ} (hn : n < 16) (k : ℕ) :
    decodeTag lib (16*k+n) = digits n ((lib n).rep k) := by
  rw [decodeTag, show (16*k+n)%16 = n by omega, show (16*k+n)/16 = k by omega]

theorem tags_correct (lib : Library) (s : List ℕ) (h : Sound lib s) (w : ℕ) :
    Recode (unpack s w) ((tags lib s w).map (decodeTag lib)) := by
  induction s generalizing w with
  | nil => exact .refl _
  | cons n t ih =>
    have hv := h n List.mem_cons_self
    have he := hv.same _ (cut_lt (2*n) w)
    rw [digits_cut] at he
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) (w >>> (2*n))
    rw [tags]
    refine Recode.trans ?_ (reorder ((place_perm _ _).map (decodeTag lib)))
    rw [List.map_cons, decodeTag_eq lib hv.short]
    exact he.append ht

def sameOrbit (lib : Library) (s : List ℕ) (x y p : ℕ) : Bool :=
  permOK p && (tags lib s x == tags lib s (recolour p y))

theorem sameOrbit_sound {lib : Library} {s : List ℕ} (hl : Sound lib s)
    (hn : s.sum ≤ 20) {x y p : ℕ} (h : sameOrbit lib s x y p = true) :
    Recode (unpack s x) (draw (palette p) (unpack s y)) := by
  rw [sameOrbit, Bool.and_eq_true, beq_iff_eq] at h
  rw [← recolour_word _ _ h.1 hn]
  have hx := tags_correct lib s hl x
  rw [h.2] at hx
  exact hx.trans (tags_correct lib s hl _).symm

theorem return_to_row {lib : Library} {s : List ℕ} (hl : Sound lib s)
    (hn : s.sum ≤ 20) {x y p : ℕ} (h : sameOrbit lib s x y p = true) :
    ThreatAt s x → ThreatAt s y := by
  have hπ := palette_injective (p := p) (Bool.and_eq_true _ _ |>.mp h).1
  let σ := Equiv.ofBijective (palette p)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hπ,rfl⟩)
  intro hx
  have he := ((sameOrbit_sound hl hn h).whole.mp hx).palette σ.symm σ.symm.injective
  have hid : draw σ.symm (draw (palette p) (unpack s y)) = unpack s y := by
    change draw σ.symm (draw σ _) = _
    simp [draw, Function.comp_def]
  rw [hid] at he
  exact he

end Proof.Packed
