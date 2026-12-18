import StrongColoring.Proof.HalfBlocks
import StrongColoring.Proof.Konig
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# An independent transversal of four-blocks

On two chosen vertices from each block the base edges and the block pairs
are both matchings. Treat vertices as incidences and use the two-colour
case of König's theorem. A shared edge simply gives parallel incidences.
-/

namespace Proof.ElementaryIT

open SimpleGraph Spec

variable {V : Type} {G : SimpleGraph V} {p : V → V}

/-- A selection of one vertex in every occupied fibre, independent in the base. -/
structure Picks (G : SimpleGraph V) (p : V → V) (s : Set V) : Prop where
  indep : ∀ x ∈ s, ∀ y ∈ s, ¬G.Adj x y
  inj : Set.InjOn p s
  hits : ∀ x, ∃ y ∈ s, p y = p x

def cell (G : SimpleGraph V) (s : Set V) (x : V) : Set V :=
  insert x {y ∈ s | G.Adj x y}

theorem Sparse.equal_cell {s : Set V} (h : Sparse G s) {x y : V}
    (hx : x ∈ s) (hy : y ∈ s) (he : G.Adj x y) :
    cell G s x = cell G s y := by
  have pair (a b : V) (ha : a ∈ s) (hb : b ∈ s) (e : G.Adj a b) :
      cell G s a = {a,b} := by
    unfold cell
    congr 1
    ext c
    exact ⟨fun hc => h a ha c hc.1 b hb hc.2 e, by rintro rfl; exact ⟨hb,e⟩⟩
  rw [pair x y hx hy he, pair y x hy hx he.symm, Set.pair_comm]

theorem Sparse.small_cell [Finite V] {s : Set V} (h : Sparse G s) {x : V} (hx : x ∈ s) :
    (cell G s x).ncard ≤ 2 := by
  have hn : {y ∈ s | G.Adj x y}.ncard ≤ 1 := by
    rw [Set.ncard_le_one]
    exact fun y hy z hz => h x hx y hy.1 z hz.1 hy.2 hz.2
  exact (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ hn)

variable [Fintype V]

private theorem select_pairs (p : V → V) (s : Set V)
    (h : ∀ v, 2 ≤ {x ∈ s | p x = p v}.ncard) :
    ∃ f : Set.range p × Bool → V, Function.Injective f ∧
      (∀ e, f e ∈ s) ∧ (∀ e, p (f e) = e.1.val) := by
  classical
  have two (b : Set.range p) : ∃ f : Bool → V, Function.Injective f ∧
      ∀ i, f i ∈ s ∧ p (f i) = b.val := by
    obtain ⟨b,v,rfl⟩ := b
    have hn : ¬{x ∈ s | p x = p v}.ncard ≤ 1 := Nat.not_le_of_lt (h v)
    rw [Set.ncard_le_one] at hn
    push Not at hn
    obtain ⟨x,hx,y,hy,hxy⟩ := hn
    refine ⟨fun i => if i then x else y, ?_, ?_⟩
    · intro i j e
      cases i <;> cases j <;> simp [hxy, Ne.symm hxy] at e ⊢
    · rintro (_ | _)
      · exact hy
      · exact hx
  choose f hf hm using two
  refine ⟨fun e => f e.1 e.2, ?_, fun e => (hm _ _).1, fun e => (hm _ _).2⟩
  rintro ⟨a,i⟩ ⟨b,j⟩ he
  change f a i = f b j at he
  have hab : a = b := Subtype.ext (((hm a i).2.symm.trans
    (congrArg p he)).trans (hm b j).2)
  subst b
  rw [hf a he]

theorem sparse_picks (p : V → V) (s : Set V) (h : Sparse G s)
    (hs : ∀ v, 2 ≤ {x ∈ s | p x = p v}.ncard) : ∃ t, Picks G p t := by
  classical
  obtain ⟨f,hf,hmem,hl⟩ := select_pairs p s hs
  let L : Set.range p × Bool → Set.range p := Prod.fst
  let R := cell G s ∘ f
  have left (b : Set.range p) : {e | L e = b}.ncard ≤ 2 := by
    have he : {e | L e = b}.ncard ≤ (Set.univ : Set Bool).ncard :=
      Set.ncard_le_ncard_of_injOn Prod.snd (fun _ _ => Set.mem_univ _)
        (fun _ hx _ hy h' => Prod.ext (Eq.trans hx (Eq.symm hy)) h')
    simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using he
  have right : ∀ a, {e | R e = a}.ncard ≤ 2 := by
    apply fibre_le_of_occupied
    intro e
    refine (Set.ncard_le_ncard_of_injOn f ?_ hf.injOn).trans (h.small_cell (hmem e))
    intro d hd
    change R d = R e at hd
    change f d ∈ R e
    rw [← hd]
    exact Set.mem_insert _ _
  obtain ⟨c,hc⟩ := Konig.colour 2 L R left right
  let t := f '' {e | c e = 0}
  refine ⟨t, ?_, ?_, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ e
    have he : R x = R y := h.equal_cell (hmem x) (hmem y) e
    exact e.ne (congrArg f (hc x trivial y trivial (.inr he) (Eq.trans hx (Eq.symm hy))))
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ eq
    have he : L x = L y := Subtype.ext ((hl x).symm.trans (eq.trans (hl y)))
    exact congrArg f (hc x trivial y trivial (.inl he) (Eq.trans hx (Eq.symm hy)))
  · intro x
    let b : Set.range p := ⟨p x, x, rfl⟩
    have hn : c (b,false) ≠ c (b,true) := by
      intro eq
      have he := hc (b,false) trivial (b,true) trivial (.inl rfl) eq
      simp at he
    have hz : c (b,false) = 0 ∨ c (b,true) = 0 := by omega
    rcases hz with e | e
    · exact ⟨_, ⟨(b,false),e,rfl⟩, hl _⟩
    · exact ⟨_, ⟨(b,true),e,rfl⟩, hl _⟩

theorem exists_picks [DecidableRel G.Adj] (hd : ∀ v, G.degree v ≤ 2)
    (p : V → V) (hp : IsFourBlockPartition p) : ∃ s, Picks G p s := by
  obtain ⟨a,ha,he⟩ := half_blocks hd p hp
  exact sparse_picks _ _ ha he

theorem IndependentTransversal (V : Type) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : V → V) (hg : IsCycleUnion G) (hp : IsFourBlockPartition p) :
    ∃ s : Set V, G.IsIndepSet s ∧ ∀ v, {w | p w = p v ∧ w ∈ s}.ncard = 1 := by
  obtain ⟨s,h⟩ := exists_picks (G := G) (fun v => by rcases hg v with hv | hv <;> omega) p hp
  refine ⟨s, fun x hx y hy _ => h.indep _ hx _ hy, ?_⟩
  intro v
  obtain ⟨x,hx,he⟩ := h.hits v
  rw [Set.ncard_eq_one]
  refine ⟨x, Set.ext fun y => ⟨fun hy => h.inj hy.2 hx (hy.1.trans he.symm), ?_⟩⟩
  rintro rfl
  exact ⟨he,hx⟩

end Proof.ElementaryIT
