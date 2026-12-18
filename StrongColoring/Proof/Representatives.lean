import StrongColoring.Proof.Helpers
import Mathlib.Combinatorics.Hall.Basic

/-!
# Representatives for a subfamily

This form of Hall's theorem permits a prescribed set of left vertices and
arbitrary ambient labels on both sides.
-/

namespace Proof

variable {A B : Type}

theorem representatives [Finite B] [Nonempty B] (s : Set A) (r : A → B → Prop)
    (h : ∀ t ⊆ s, t.ncard ≤ {b | ∃ a ∈ t, r a b}.ncard) :
    ∃ f : A → B, Set.InjOn f s ∧ ∀ a ∈ s, r a (f a) := by
  classical
  let _ := Fintype.ofFinite B
  let choices := fun a : s => {b | r a.val b}.toFinset
  have hall (t : Finset s) : t.card ≤ (t.biUnion choices).card := by
    let u := Subtype.val '' (t : Set s)
    have he : u.ncard = t.card := by
      unfold u
      rw [Set.ncard_image_of_injective _ Subtype.val_injective,
        Set.ncard_coe_finset]
    have hh : {b | ∃ a ∈ u, r a b} = ↑(t.biUnion choices) := by
      ext b
      simp [u, choices]
    rw [← he, ← Set.ncard_coe_finset, ← hh]
    exact h u (by rintro _ ⟨a,_,rfl⟩; exact a.property)
  obtain ⟨g,hg,hr⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective choices).mp hall
  let f := fun a => if ha : a ∈ s then g ⟨a,ha⟩ else Classical.arbitrary B
  have hf (a : A) (ha : a ∈ s) : f a = g ⟨a,ha⟩ := by simp [f, ha]
  refine ⟨f, ?_, ?_⟩
  · intro x hx y hy e
    rw [hf x hx, hf y hy] at e
    exact congrArg Subtype.val (hg e)
  · intro a ha
    rw [hf a ha]
    exact Set.mem_toFinset.mp (hr ⟨a, ha⟩)

/-- When all vertices outside the triangle in its incident blocks have
distinct colours, Hall's condition holds for the remaining three positions.
A family in one block has enough unused colours there. A family meeting
two blocks has every colour available somewhere. -/
theorem complete_clique [Finite A] {k : ℕ} [NeZero k] (t : Set A) (p : A → B)
    (ht : t.ncard ≤ k) (hp : ∀ i, {a | p a = i}.ncard ≤ k)
    (c : A → Fin k) (hc : Set.InjOn c {x | x ∉ t ∧ p x ∈ p '' t}) :
    ∃ f : A → Fin k, Set.InjOn f t ∧
      ∀ a ∈ t, ∀ x ∉ t, p x = p a → c x ≠ f a := by
  classical
  let r := fun a i => ∀ x ∉ t, p x = p a → c x ≠ i
  apply representatives t r
  intro u hu
  let d := {i | ∃ a ∈ u, r a i}
  by_cases hd : d = Set.univ
  · change u.ncard ≤ d.ncard
    rw [hd, Set.ncard_univ, Nat.card_fin]
    exact (Set.ncard_le_ncard hu).trans ht
  by_cases hun : u.Nonempty
  · obtain ⟨a, ha⟩ := hun
    have hn : ¬∀ i, i ∈ d := fun h => hd (Set.eq_univ_of_forall h)
    obtain ⟨i, hi⟩ := not_forall.mp hn
    have miss (b : A) (hb : b ∈ u) : ∃ x ∉ t, p x = p b ∧ c x = i := by
      by_contra! h
      exact hi ⟨b, hb, h⟩
    obtain ⟨x, hx, he, hci⟩ := miss a ha
    have hs : u ⊆ {y | p y = p a} := by
      intro b hb
      obtain ⟨y, hy, hyb, hj⟩ := miss b hb
      have hxy := hc (show x ∈ _ from ⟨hx, a, hu ha, he.symm⟩)
        (show y ∈ _ from ⟨hy, b, hu hb, hyb.symm⟩) (hci.trans hj.symm)
      exact hyb.symm.trans (hxy ▸ he)
    let v := {x | x ∉ t ∧ p x = p a}
    have hle : u.ncard + v.ncard ≤ k := by
      rw [← Set.ncard_union_eq (show Disjoint u v from
        Set.disjoint_left.mpr (fun _ h g => g.1 (hu h)))]
      exact (Set.ncard_le_ncard (Set.union_subset hs fun _ h => h.2)).trans (hp _)
    have hd' : (c '' v)ᶜ ⊆ d := by
      intro j hj
      exact ⟨a, ha, fun z hz he e => hj ⟨z, ⟨hz, he⟩, e⟩⟩
    have h1 := Set.ncard_le_ncard hd'
    have h2 := Set.ncard_add_ncard_compl (c '' v)
    rw [Nat.card_fin] at h2
    have h3 : (c '' v).ncard ≤ v.ncard := Set.ncard_image_le
    change u.ncard ≤ d.ncard
    omega
  · rw [Set.not_nonempty_iff_eq_empty.mp hun, Set.ncard_empty]
    exact Nat.zero_le _

end Proof
