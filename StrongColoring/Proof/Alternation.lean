import StrongColoring.Proof.Helpers

/-!
# Alternating choices

Adapted from the elementary argument in the appendix of J. McDonald and
G. J. Puleo, Strong coloring 2-regular graphs: Cycle restrictions and partial
colorings, J. Graph Theory (2022), doi:10.1002/jgt.22800.
Each player first offers the successor of the current vertex to the other
player, and if it is unavailable, offers any remaining neighbour.
-/

namespace Proof.ElementaryIT

variable {V : Type}

structure Arrows (V : Type) where
  edge : V → V → Prop
  irreflexive : ∀ x, ¬edge x x
  unique : ∀ x y z, edge x y → edge x z → y = z

/-- If an arrow stays within a part, its target has a neighbour in the other part. -/
def Guard (d : Arrows V) (a b : Set V) : Prop :=
  ∀ x ∈ a, ∀ y ∈ a, d.edge x y → ∃ z ∈ b, d.edge y z ∨ d.edge z y

private theorem offer (d : Arrows V) (x : V) (s : Set V) (hs : s.Nonempty) :
    ∃ y ∈ s, (∀ z ∈ s, d.edge x z → z = y) ∧
      (∀ z ∈ s, d.edge z x → d.edge x y ∨ d.edge y x) := by
  by_cases h : ∃ y ∈ s, d.edge x y
  · obtain ⟨y,hy,e⟩ := h
    exact ⟨y,hy, fun z _ hz => d.unique _ _ _ hz e, fun _ _ _ => .inl e⟩
  push Not at h
  by_cases he : ∃ y ∈ s, d.edge y x
  · obtain ⟨y,hy,e⟩ := he
    exact ⟨y,hy,fun z hz e => (h z hz e).elim, fun _ _ _ => .inr e⟩
  push Not at he
  obtain ⟨y,hy⟩ := hs
  exact ⟨y,hy,fun z hz e => (h z hz e).elim,fun z hz e => (he z hz e).elim⟩

theorem alternate [Finite V] (d e : Arrows V) (s : Set V) (x : V) (hx : x ∈ s) :
    ∃ a b : Set V, x ∈ a ∧ a ∪ b = s ∧ Disjoint a b ∧ Guard d a b ∧ Guard e b a := by
  classical
  induction s using WellFounded.induction (measure (fun t : Set V => t.ncard)).wf
      generalizing d e x with
  | h s ih =>
    let t := s \ {x}
    have xt : x ∉ t := fun h => h.2 rfl
    have heq : insert x t = s := Set.insert_sdiff_self_of_mem hx
    rcases t.eq_empty_or_nonempty with ht | ht
    · rw [ht] at heq
      refine ⟨{x}, ∅, rfl, ?_, by simp, ?_, ?_⟩
      · simpa using heq
      · simpa [Guard] using d.irreflexive x
      · simp [Guard]
    obtain ⟨y,hy,hout,hin⟩ := offer d x t ht
    have hlt : t.ncard < s.ncard :=
      Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun h => xt (h hx)⟩
    obtain ⟨b,a,hb,heab,hd,gb,ga⟩ := ih t hlt e d y hy
    have ha : a ⊆ t := fun _ h => heab ▸ (show _ ∈ b ∪ a from .inr h)
    have hb' : b ⊆ t := fun _ h => heab ▸ (show _ ∈ b ∪ a from .inl h)
    refine ⟨insert x a,b,Set.mem_insert _ _, ?_,?_,?_,?_⟩
    · rw [Set.insert_union, Set.union_comm a b, heab, heq]
    · refine Set.disjoint_left.mpr ?_
      rintro u (rfl | h) h'
      · exact xt (hb' h')
      · exact Set.disjoint_left.mp hd h' h
    · intro u hu v hv h
      rcases Set.mem_insert_iff.mp hu with hu | hu <;> rcases Set.mem_insert_iff.mp hv with hv | hv
      · subst u v
        exact (d.irreflexive _ h).elim
      · subst u
        exact (Set.disjoint_left.mp hd hb ((hout v (ha hv) h) ▸ hv)).elim
      · subst v
        exact ⟨y,hb,hin u (ha hu) h⟩
      · exact ga u hu v hv h
    · intro u hu v hv h
      obtain ⟨z,hz,h'⟩ := gb u hu v hv h
      exact ⟨z,.inr hz,h'⟩

end Proof.ElementaryIT
