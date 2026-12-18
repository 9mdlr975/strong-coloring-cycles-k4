import StrongColoring.Proof.PathSlots
import StrongColoring.Proof.Representatives

/-!
# One base triangle and a linear forest

This is the one-triangle case of the path-extension question of L.-D. Öhman
(Section 5). The path argument uses parity in the spirit of the theorem of
H. Fleischner and M. Stiebitz (1992), doi:10.1016/0012-365X(92)90588-7.

If the base triangle meets three distinct blocks, reserve its colours in
those blocks. If a block contains two or three triangle vertices, the
remaining positions of all incident blocks fit into one ordinary triple.
In that case Hall selection completes the triangle after colouring the path.
-/

namespace Proof

open SimpleGraph Spec Decomp Strands

variable {V I : Type} [Fintype V] [Fintype I] {G : SimpleGraph V}

omit [Fintype V] [Fintype I] in
private theorem glue_triangle (q : V → I) (t : Set V)
    (ht : ∀ x y, G.Adj x y → (x ∈ t ↔ y ∈ t)) (c f : V → Colour)
    (hc : ∀ x ∈ tᶜ, ∀ y, G.Adj x y → c x ≠ c y)
    (hp : ∀ x ∈ tᶜ, ∀ y ∈ tᶜ, q x = q y → c x = c y → x = y)
    (hf : Set.InjOn f t)
    (hm : ∀ x ∈ t, ∀ y ∉ t, q y = q x → c y ≠ f x) :
    (G ⊔ cliquesOf q).Colorable 3 := by
  classical
  let g := fun x => if x ∈ t then f x else c x
  refine ⟨Coloring.mk g ?_⟩
  intro x y he eq
  rw [sup_adj, cliquesOf_adj_iff] at he
  unfold g at eq
  split at eq <;> rename_i hx <;> split at eq <;> rename_i hy
  · exact he.elim (fun e => e.ne (hf hx hy eq)) (fun h => h.1 (hf hx hy eq))
  · exact he.elim (fun e => hy ((ht _ _ e).mp hx)) (fun h => hm _ hx _ hy h.2.symm eq.symm)
  · exact he.elim (fun e => hx ((ht _ _ e).mpr hy)) (fun h => hm _ hy _ hx h.2 eq)
  · exact he.elim (fun e => hc _ hx _ e eq) (fun h => h.1 (hp _ hx _ hy h.2 eq))

private theorem distinct_blocks (q : V → I) (hq : ∀ i, {x | q x = i}.ncard ≤ 3)
    (t : Set V) (ht : t.ncard ≤ 3) (htg : ∀ x y, G.Adj x y → (x ∈ t ↔ y ∈ t))
    (l : List V) (hl : l.Nodup) (hml : ∀ v, v ∈ l ↔ v ∈ tᶜ)
    (hel : Covers G l tᶜ) (hinj : Set.InjOn q t) :
    (G ⊔ cliquesOf q).Colorable 3 := by
  classical
  obtain ⟨f,hf,_⟩ := representatives t (fun _ (_ : Colour) => True) (by
    intro u hu
    rcases u.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · simp
    · rw [Set.eq_univ_of_forall (s := {b : Colour | ∃ a ∈ u, True})
        (fun _ => ⟨x,hx,trivial⟩), Set.ncard_univ, Nat.card_fin]
      exact (Set.ncard_le_ncard hu).trans ht)
  let label : I → Colour ⊕ I := fun i =>
    if h : i ∈ q '' t then .inl (f h.choose) else .inr i
  have lab (x : V) (hx : x ∈ t) : label (q x) = .inl (f x) := by
    have h : q x ∈ q '' t := ⟨x,hx,rfl⟩
    have e : h.choose = x := hinj h.choose_spec.1 hx h.choose_spec.2
    simp only [label, dite_eq_left h, e]
  have hi : Function.Injective label := by
    intro i j h
    by_cases hu : i ∈ q '' t
    · obtain ⟨x,hx,rfl⟩ := hu
      rw [lab x hx] at h
      by_cases hv : j ∈ q '' t
      · obtain ⟨y,hy,rfl⟩ := hv
        rw [lab y hy] at h
        exact congrArg q (hf hx hy (Sum.inl.inj h))
      · simp only [label, dite_eq_right hv] at h
        contradiction
    · by_cases hv : j ∈ q '' t
      · simp only [label, dite_eq_right hu, dite_eq_left hv] at h
        contradiction
      · simp only [label, dite_eq_right hu, dite_eq_right hv] at h
        exact Sum.inr.inj h
  have bound (a : Colour ⊕ I) :
      {v ∈ tᶜ | (label ∘ q) v = a}.ncard ≤ capacity a := by
    rcases {v ∈ tᶜ | (label ∘ q) v = a}.eq_empty_or_nonempty with he | ⟨x,_,rfl⟩
    · rw [he, Set.ncard_empty]; exact Nat.zero_le _
    have sub : {v ∈ tᶜ | (label ∘ q) v = (label ∘ q) x} ⊆ {v | q v = q x} :=
      fun _ hv => hi hv.2
    by_cases h : q x ∈ q '' t
    · obtain ⟨y,hy,he⟩ := h
      have lt := Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset sub).mpr
        ⟨y, he, fun hv => hv.1 hy⟩)
      rw [show capacity ((label ∘ q) x) = 2 by rw [Function.comp_apply, ← he, lab y hy]; rfl]
      exact Nat.le_of_lt_succ (lt_of_lt_of_le lt (hq _))
    · have he : (label ∘ q) x = .inr (q x) := by simp only [Function.comp_apply, label, dite_eq_right h]
      rw [show capacity ((label ∘ q) x) = 3 by rw [he]; rfl]
      exact (Set.ncard_le_ncard sub).trans (hq _)
  obtain ⟨c,hc,hp,hm⟩ := path_colours _ _ _ hl hml hel bound
  refine glue_triangle q t htg c f hc (fun x hx y hy e =>
    hp x hx y hy (congrArg label e)) hf ?_
  intro x hx y hy e
  exact hm _ hy _ ((congrArg label e).trans (lab x hx))

private theorem shared_block (q : V → I) (hq : ∀ i, {x | q x = i}.ncard ≤ 3)
    (t : Set V) (ht : t.ncard ≤ 3) (htg : ∀ x y, G.Adj x y → (x ∈ t ↔ y ∈ t))
    (l : List V) (hl : l.Nodup) (hml : ∀ v, v ∈ l ↔ v ∈ tᶜ)
    (hel : Covers G l tᶜ) (hn : ¬Set.InjOn q t) :
    (G ⊔ cliquesOf q).Colorable 3 := by
  classical
  let b := q '' t
  have hlt : b.ncard < t.ncard :=
    lt_of_le_of_ne Set.ncard_image_le (fun he => hn (Set.injOn_of_ncard_image_eq he))
  let u := {x | x ∉ t ∧ q x ∈ b}
  have hu : u.ncard ≤ 3 := by
    have he : t ∪ u = {x | q x ∈ b.toFinset} := by
      ext x
      rw [Set.mem_ofPred, Set.mem_toFinset]
      constructor
      · exact fun h => h.elim (fun hx => ⟨x, hx, rfl⟩) (fun h => h.2)
      · intro hx
        by_cases h : x ∈ t
        · exact .inl h
        · exact .inr ⟨h,hx⟩
    have hle : (t ∪ u).ncard ≤ b.ncard * 3 := by
      rw [he, ncard_fibres, Set.ncard_eq_toFinset_card' b]
      exact Finset.sum_le_card_nsmul _ _ _ (fun i _ => hq i)
    rw [Set.ncard_union_eq (show Disjoint t u from
      Set.disjoint_left.mpr (fun _ h g => g.1 h))] at hle
    omega
  let label : I → Colour ⊕ Option I := fun i => .inr (if i ∈ b then none else some i)
  have bound (a : Colour ⊕ Option I) :
      {v ∈ tᶜ | (label ∘ q) v = a}.ncard ≤ capacity a := by
    rcases a with i | _ | i
    · simp [label]
    · simpa [label, u, capacity] using hu
    · refine (Set.ncard_le_ncard (t := {v | q v = i}) ?_).trans (hq i)
      rintro x ⟨_,hx⟩
      simp only [Function.comp_apply, label, Sum.inr.injEq] at hx
      split at hx
      · contradiction
      · exact Option.some.inj hx
  obtain ⟨c,hc,hp,_⟩ := path_colours _ _ _ hl hml hel bound
  have inj : Set.InjOn c u := by
    intro x hx y hy
    exact hp x hx.1 y hy.1 (by simp [label, hx.2, hy.2])
  obtain ⟨f, hf, hm⟩ := complete_clique t q ht hq c inj
  exact glue_triangle q t htg c f hc
    (fun x hx y hy e => hp x hx y hy (congrArg label e)) hf hm

/-- The label type can be independent of the vertex type. This allows
restriction to the complement of a transversal without relabelling. -/
theorem one_triangle [DecidableRel G.Adj] (q : V → I) (hg : IsOneTriangleLinearForest G)
    (hq : ∀ i, {x | q x = i}.ncard ≤ 3) : (G ⊔ cliquesOf q).Colorable 3 := by
  classical
  let t := {x | IsTriangleComponent G (G.connectedComponentMk x)}
  have ht : t.ncard ≤ 3 := by
    rcases t.eq_empty_or_nonempty with he | ⟨x,hx⟩
    · simp [he]
    have h : t ⊆ (G.connectedComponentMk x).supp := by
      intro y hy
      exact (Set.ncard_le_one (Set.toFinite _)).mp hg.2.2 _ hy _ hx
    exact (Set.ncard_le_ncard h).trans (le_of_eq hx.1)
  have htg (x y : V) (e : G.Adj x y) : x ∈ t ↔ y ∈ t := by
    simp only [t, Set.mem_ofPred_eq, same_component e]
  obtain ⟨l,hl,hm,he⟩ := forest_layout hg
  by_cases hi : Set.InjOn q t
  · exact distinct_blocks q hq t ht htg l hl hm he hi
  · exact shared_block q hq t ht htg l hl hm he hi

theorem LemmaA : Spec.LemmaA := by
  intro V _ G _ q hg hq
  exact one_triangle q hg (fibre_le_of_occupied q hq)

end Proof
