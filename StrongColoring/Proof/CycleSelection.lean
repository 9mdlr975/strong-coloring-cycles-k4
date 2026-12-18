import StrongColoring.Proof.Decomp
import StrongColoring.Proof.ElementaryIT

/-!
# Meeting the cycles

Add one new block label available only to triangles. A Hall matching then
reserves distinct genuine blocks for every cycle except possibly one triangle.
We maximise the set of chosen reserved incidences under inclusion. An unhit
cycle with a genuine reservation would permit a single-block replacement.
-/

namespace Proof.ElementaryIT

open SimpleGraph Spec Decomp

variable {V : Type} {G : SimpleGraph V} {p : V → V}

def available (p : V → V) (C : G.ConnectedComponent) : Option V → Prop
  | none => IsTriangleComponent G C
  | some b => ∃ x ∈ C.supp, p x = b

def Missed (s : Set V) (C : G.ConnectedComponent) : Prop :=
  ∀ x ∈ C.supp, x ∉ s

theorem Picks.replace {s : Set V} (hs : Picks G p s) (x : V)
    (hn : ∀ y ∈ s, ¬G.Adj x y) :
    Picks G p (insert x {y ∈ s | p y ≠ p x}) := by
  constructor
  · intro u hu v hv
    rcases Set.mem_insert_iff.mp hu with h | h <;> rcases Set.mem_insert_iff.mp hv with k | k
    · subst u v; exact fun e => e.ne rfl
    · subst u; exact hn _ k.1
    · subst v; exact fun e => hn _ h.1 e.symm
    · exact hs.indep _ h.1 _ k.1
  · intro u hu v hv e
    rcases Set.mem_insert_iff.mp hu with h | h <;> rcases Set.mem_insert_iff.mp hv with k | k
    · exact h.trans k.symm
    · subst u; exact (k.2 e.symm).elim
    · subst v; exact (h.2 e).elim
    · exact hs.inj h.1 k.1 e
  · intro u
    by_cases h : p u = p x
    · exact ⟨x, Set.mem_insert _ _, h.symm⟩
    obtain ⟨y,hy,he⟩ := hs.hits u
    exact ⟨y, .inr ⟨hy,fun e => h (he.symm.trans e)⟩, he⟩

variable [Fintype V] [DecidableRel G.Adj]

theorem reserve (hg : IsCycleUnion G) (hp : IsFourBlockPartition p)
    (hd : CycleBlockHallDeficiencyLeOne G p) :
    ∃ f : G.ConnectedComponent → Option V, Set.InjOn f {C | IsCycleComponent G C} ∧
      ∀ C, IsCycleComponent G C → available p C (f C) := by
  classical
  apply representatives {C | IsCycleComponent G C} (available p)
  intro s hs
  let t := {b : Option V | ∃ C ∈ s, available p C b}
  have sub : some '' (blocks p s) ⊆ t := by
    rintro _ ⟨b,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,hx,x,rfl,rfl⟩
  change s.ncard ≤ t.ncard
  by_cases h : ∃ C ∈ s, IsTriangleComponent G C
  · have he : none ∈ t := h
    have hlt := Set.ncard_lt_ncard (show some '' (blocks p s) ⊂ t from
      ⟨sub, fun h => by have := h he; simp at this⟩)
    rw [Set.ncard_image_of_injective _ (Option.some_injective V)] at hlt
    exact (hd s (fun _ h => hs h)).trans hlt
  · push Not at h
    have hle := Set.ncard_le_ncard sub
    rw [Set.ncard_image_of_injective _ (Option.some_injective V)] at hle
    exact (hall_without_triangles hg p hp s (fun _ h => hs h) h).trans hle

theorem cycle_selection (hg : IsCycleUnion G) (hp : IsFourBlockPartition p)
    (hd : CycleBlockHallDeficiencyLeOne G p) :
    ∃ s, Picks G p s ∧
      (∀ C : G.ConnectedComponent, IsCycleComponent G C → Missed s C → IsTriangleComponent G C) ∧
      ∀ C D : G.ConnectedComponent, IsCycleComponent G C → IsCycleComponent G D →
        Missed s C → Missed s D → C = D := by
  classical
  obtain ⟨f, hi, ha⟩ := reserve hg hp hd
  let t := {x | IsCycleComponent G (G.connectedComponentMk x) ∧
    f (G.connectedComponentMk x) = some (p x)}
  let all := {s | Picks G p s}
  have hne : all.Nonempty := exists_picks (G := G)
    (fun v => by rcases hg v with hv | hv <;> omega) p hp
  obtain ⟨s,⟨hs, hmax⟩⟩ := Set.Finite.exists_maximalFor (fun s => s ∩ t) all
    (Set.toFinite _) hne
  have key (C : G.ConnectedComponent) (hc : IsCycleComponent G C) (hm : Missed s C) :
      f C = none := by
    have h := ha C hc
    cases e : f C with
    | none => rfl
    | some b =>
      rw [e] at h
      obtain ⟨x,hx,rfl⟩ := h
      have hx' : G.connectedComponentMk x = C := hx
      have hn (y : V) (hy : y ∈ s) (hxy : G.Adj x y) : False :=
        hm y ((same_component hxy).symm.trans hx') hy
      have hle : s ∩ t ⊆ insert x {y ∈ s | p y ≠ p x} ∩ t := by
        rintro y ⟨hy,hyt⟩
        refine ⟨.inr ⟨hy, ?_⟩,hyt⟩
        intro he
        have ey : G.connectedComponentMk y = C :=
          hi hyt.1 hc (hyt.2.trans ((congrArg some he).trans e.symm))
        exact hm y ey hy
      have hxt : x ∈ t := by simp only [t, Set.mem_ofPred_eq, hx', hc, e, and_self]
      exact (hm x hx (hmax (Picks.replace hs x hn) hle ⟨.inl rfl,hxt⟩).1).elim
  refine ⟨s, hs, ?_, ?_⟩
  · intro c hc hm
    have h := ha c hc
    rw [key c hc hm] at h
    exact h
  · intro c d hc hd hmc hmd
    exact hi hc hd ((key c hc hmc).trans (key d hd hmd).symm)

end Proof.ElementaryIT
