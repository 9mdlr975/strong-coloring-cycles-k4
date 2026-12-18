import StrongColoring.Proof.Konig
import Mathlib.Logic.Equiv.Fintype

/-!
# Pairing the terminals of a two-colour subgraph

The forward set of a source and the backward set of a sink can meet only
when that source leads to that sink. The resulting partial matching of the
two terminal classes extends to an injection of the smaller class into the
larger. Requiring the two members of each additional pair to switch together
merely restricts the available switches.
-/

namespace Proof.Kempe

open Relation Konig

abbrev Colour := Fin 4

variable {J : Type}

structure Pairing (s t : Set J) (f : J → J) : Prop where
  maps : Set.MapsTo f s t
  inj : Set.InjOn f s

/-- A partial one-to-one relation on two finite sets can be completed while
keeping all prescribed pairs. -/
theorem extend_pairs [Finite J] (s t : Set J) (d : J → J → Prop)
    (hle : s.ncard ≤ t.ncard)
    (left : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ t, d x z → d y z → x = y)
    (right : ∀ x ∈ s, ∀ y ∈ t, ∀ z ∈ t, d x y → d x z → y = z) :
    ∃ f, Pairing s t f ∧ ∀ x ∈ s, ∀ y ∈ t, d x y → f x = y := by
  classical
  let _ := Fintype.ofFinite J
  obtain ⟨g⟩ : Nonempty (s ↪ t) := Function.Embedding.nonempty_of_card_le (by
    simpa only [Set.fintypeCard_eq_ncard] using hle)
  let u := {p : s × t // d p.1 p.2}
  let a := fun p : u => g p.1.1
  let b := fun p : u => p.1.2
  have ha : Function.Injective a := by
    rintro ⟨⟨x,y⟩,h⟩ ⟨⟨v,w⟩,k⟩ e
    change g x = g v at e
    obtain rfl := g.injective e
    have ey : y = w := Subtype.ext (right _ x.property _ y.property _ w.property h k)
    subst w
    rfl
  have hb : Function.Injective b := by
    rintro ⟨⟨x,y⟩,h⟩ ⟨⟨v,w⟩,k⟩ e
    change y = w at e
    subst w
    have ex : x = v := Subtype.ext (left _ x.property _ v.property _ y.property h k)
    subst v
    rfl
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair a b ha hb
  let f := fun x => if hx : x ∈ s then (π (g ⟨x,hx⟩)).val else x
  have hf (x : J) (hx : x ∈ s) : f x = (π (g ⟨x,hx⟩)).val := by simp [f,hx]
  refine ⟨f, ⟨?_,?_⟩,?_⟩
  · intro x hx
    rw [hf x hx]
    exact Subtype.property _
  · intro x hx y hy h
    rw [hf x hx, hf y hy] at h
    exact congrArg Subtype.val (g.injective (π.injective (Subtype.ext h)))
  · intro x hx y hy h
    rw [hf x hx]
    exact congrArg Subtype.val (hπ ⟨(⟨x,hx⟩,⟨y,hy⟩),h⟩)

open Classical in
noncomputable def changeAt (a b : Colour) (u : Set J) (w : J → Colour) (j : J) :=
  if j ∈ u then Equiv.swap a b (w j) else w j

def classOf (w : J → Colour) (a : Colour) : Set J := {j | w j = a}

/-- Choose the colours first. The pairing is then fixed before any subset of
its switches is requested. -/
def CanSwitch (P : (J → Colour) → Prop) : Prop :=
  ∀ w, P w → ∀ a b, a ≠ b → (classOf w a).ncard ≤ (classOf w b).ncard →
    ∃ f, Pairing (classOf w a) (classOf w b) f ∧
      ∀ u : Set J, (∀ j ∈ classOf w a, j ∈ u ↔ f j ∈ u) → P (changeAt a b u w)

variable {E L R : Type} {l : E → L} {r : E → R} {c : E → Colour} {pos : J → E}

structure Terminals (r : E → R) (pos : J → E) : Prop where
  inj : Function.Injective pos
  leaf : ∀ j e, r e = r (pos j) → e = pos j

def Realizes (l : E → L) (r : E → R) (pos : J → E) (w : J → Colour) : Prop :=
  ∃ c : E → Colour, Proper l r Set.univ c ∧ c ∘ pos = w

private theorem forward_respects {A : Type} {d : A → A → Prop} {p : A → Prop}
    (hc : Closed d p) {x y : A} (h : ReflTransGen d x y) : p x ↔ p y := by
  induction h with
  | refl => rfl
  | tail _ e ih => exact ih.trans (hc e)

private theorem backward_closed (hc : Proper l r Set.univ c) {a b : Colour} {v : L ⊕ R}
    (hv : Source (Arc l r Set.univ c b a) v) :
    Closed (Arc l r Set.univ c a b) (fun x => ReflTransGen (Arc l r Set.univ c a b) x v) := by
  have h (x : L ⊕ R) : ReflTransGen (Arc l r Set.univ c a b) x v ↔
      ReflTransGen (Arc l r Set.univ c b a) v x := by
    rw [← reflTransGen_swap]
    have he : Function.swap (Arc l r Set.univ c a b) = Arc l r Set.univ c b a :=
      funext fun _ => funext fun _ => propext arc_reverse
    rw [he]
  intro x y e
  dsimp only
  rw [h x, h y]
  exact (forward_closed hc hv (arc_reverse.mp e)).symm

private theorem terminal_source (l : E → L) (h : Terminals r pos)
    {a b : Colour} (hab : a ≠ b) {j : J} (hj : c (pos j) = a) :
    Source (Arc l r Set.univ c a b) (.inr (r (pos j))) := by
  rintro (x | y) e
  · obtain ⟨z,_,_,he,hz⟩ := e
    obtain rfl := h.leaf _ _ he
    exact hab (hj.symm.trans hz)
  · exact e

theorem terminal_switches [Finite J] (l : E → L) (h : Terminals r pos) :
    CanSwitch (Realizes l r pos) := by
  classical
  rintro _ ⟨c,hc,rfl⟩ a b hab hle
  let s := classOf (c ∘ pos) a
  let t := classOf (c ∘ pos) b
  let node : J → L ⊕ R := fun j => .inr (r (pos j))
  let D := Arc l r Set.univ c a b
  let Reach := ReflTransGen D
  have inj : Function.Injective node := by
    intro i j e
    exact h.inj (h.leaf _ _ (Sum.inr.inj e))
  have src (i) (hi : i ∈ s) : Source D (node i) := terminal_source l h hab hi
  have sink (j) (hj : j ∈ t) : Source (Arc l r Set.univ c b a) (node j) :=
    terminal_source l h hab.symm hj
  have fwd (i) (hi : i ∈ s) : Closed D (Reach (node i)) := forward_closed hc (src i hi)
  have bwd (j) (hj : j ∈ t) : Closed D (fun x => Reach x (node j)) :=
    backward_closed hc (sink j hj)
  have sources (i j) (hj : j ∈ s) (e : Reach (node i) (node j)) : i = j :=
    inj (forward_source (src _ hj) e)
  have sinks (i j) (hi : i ∈ t) (e : Reach (node i) (node j)) : i = j := by
    rcases e.cases_head with he | ⟨x,hx,_⟩
    · exact inj he
    · exact (sink _ hi _ (arc_reverse.mp hx)).elim
  obtain ⟨f,hf,hlink⟩ := extend_pairs s t (fun i j => Reach (node i) (node j)) hle (by
    intro x hx y hy z _ ex ey
    exact sources x y hy ((forward_respects (fwd _ hx) ey).mpr ex)) (by
    intro x _ y hy z hz ex ey
    exact sinks y z hy ((forward_respects (bwd _ hz) ex).mp ey))
  refine ⟨f,hf,?_⟩
  intro u hu
  let P := fun x => (∃ i ∈ s, i ∈ u ∧ Reach (node i) x) ∨ (∃ j ∈ t, j ∈ u ∧ Reach x (node j))
  have closed : Closed D P := by
    intro x y e
    apply or_congr
    · exact exists_congr fun i => and_congr_right fun hi => and_congr_right fun _ => fwd i hi e
    · exact exists_congr fun j => and_congr_right fun hj => and_congr_right fun _ => bwd j hj e
  have sel (j) (hj : j ∈ s ∨ j ∈ t) : P (node j) ↔ j ∈ u := by
    constructor
    · rintro (⟨i,hi,hiu,he⟩ | ⟨i,hi,hiu,he⟩)
      · rcases hj with hjs | hjt
        · exact sources i j hjs he ▸ hiu
        · exact hlink i hi j hjt he ▸ (hu i hi).mp hiu
      · rcases hj with hjs | hjt
        · exact (hu j hjs).mpr ((hlink j hjs i hi he).symm ▸ hiu)
        · exact (sinks j i hjt he).symm ▸ hiu
    · intro hj'
      exact hj.elim (fun h => .inl ⟨j,h,hj',.refl⟩) (fun h => .inr ⟨j,h,hj',.refl⟩)
  refine ⟨switch l c a b P, switched hc closed, ?_⟩
  funext j
  rw [Function.comp_apply, switch_right closed (Set.mem_univ _), changeAt, Function.comp_apply]
  by_cases hj : j ∈ s ∨ j ∈ t
  · split
    · rename_i h'
      exact (ite_eq_left ((sel j hj).mp h')).symm
    · rename_i h'
      exact (ite_eq_right (mt (sel j hj).mpr h')).symm
  · have hn : c (pos j) ≠ a ∧ c (pos j) ≠ b := not_or.mp hj
    simp [Equiv.swap_apply_of_ne_of_ne hn.1 hn.2]

end Proof.Kempe
