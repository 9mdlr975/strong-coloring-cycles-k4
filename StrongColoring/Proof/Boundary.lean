import StrongColoring.Proof.Balance
import Mathlib.Data.List.Chain
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Perm.Basic

/-!
# Boundary words and obstructions

A boundary is a list of cyclically ordered lists of distinct terminal edges.
An obstruction consists of an actual bipartite incidence problem with no
solution and one of its attainable boundary words. This definition retains
the interior problem through each change of colouring.
-/

namespace Proof.Kempe

open Konig

abbrev Rings (A : Type) := List (List A)

def cyclic : List Colour → Prop
  | [] => True
  | x :: l => (x :: l ++ [x]).IsChain (· ≠ ·)

def Good (w : Rings Colour) : Prop := ∀ l ∈ w, cyclic l

def shape {A : Type} (w : Rings A) : List ℕ := w.map List.length

def draw {A B : Type} (f : A → B) (w : Rings A) : Rings B := w.map (List.map f)

@[simp] theorem draw_shape {A B : Type} (f : A → B) (w : Rings A) :
    shape (draw f w) = shape w := by simp [shape, draw, Function.comp_def]

@[simp] theorem draw_flatten {A B : Type} (f : A → B) (w : Rings A) :
    (draw f w).flatten = w.flatten.map f := List.map_flatten.symm

theorem rings_ext {A : Type} {x y : Rings A} (hs : shape x = shape y)
    (hf : x.flatten = y.flatten) : x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [shape]
  | cons u x ih =>
    cases y with
    | nil => simp [shape] at hs
    | cons v y =>
      obtain ⟨hl,hs'⟩ := List.cons.inj hs
      change u.length = v.length at hl
      rw [List.flatten_cons, List.flatten_cons] at hf
      have h : u = v := by
        have h := congrArg (List.take u.length) hf
        simpa only [List.take_left, hl, List.take_left'] using h
      subst v
      exact congrArg (List.cons u) (ih hs' (List.append_cancel_left hf))

theorem cyclic_swap (u v : List Colour) : cyclic (u ++ v) ↔ cyclic (v ++ u) := by
  cases u with
  | nil => simp
  | cons x u =>
    cases v with
    | nil => simp
    | cons y v =>
      change ((x :: u) ++ y :: v ++ [x]).IsChain (· ≠ ·) ↔
        ((y :: v) ++ x :: u ++ [y]).IsChain (· ≠ ·)
      simp only [List.append_assoc, List.cons_append]
      rw [List.isChain_cons_split, List.isChain_cons_split (a := y) (c := x) (l₁ := v) (l₂ := u ++ [y])]
      exact and_comm

theorem cyclic_reverse (u : List Colour) : cyclic u.reverse ↔ cyclic u := by
  cases u with
  | nil => rfl
  | cons x l =>
    rw [List.reverse_cons, cyclic_swap]
    change (x :: l.reverse ++ [x]).IsChain (· ≠ ·) ↔ (x :: l ++ [x]).IsChain (· ≠ ·)
    have e : x :: l.reverse ++ [x] = (x :: l ++ [x]).reverse := by simp
    rw [e, List.isChain_reverse]
    exact List.IsChain.iff (fun _ _ => ne_comm)

@[simp] theorem good_cons (x : List Colour) (xs : Rings Colour) :
    Good (x :: xs) ↔ cyclic x ∧ Good xs := by simp [Good]

variable {E L R : Type} {l : E → L} {r : E → R} {t t' : Rings E}

structure Boundary (r : E → R) (t : Rings E) : Prop where
  nodup : t.flatten.Nodup
  leaf : ∀ x ∈ t.flatten, ∀ e, r e = r x → e = x

def Solved (l : E → L) (r : E → R) (t : Rings E) : Prop :=
  ∃ c : E → Colour, Proper l r Set.univ c ∧ Good (draw c t)

def Obstruction (w : Rings Colour) : Prop :=
  ∃ (E L R : Type) (l : E → L) (r : E → R) (t : Rings E),
    Boundary r t ∧ ¬Solved l r t ∧ ∃ c, Proper l r Set.univ c ∧ draw c t = w

theorem Boundary.perm (h : Boundary r t) (hp : t.flatten.Perm t'.flatten) : Boundary r t' :=
  ⟨hp.nodup_iff.mp h.nodup, fun x hx => h.leaf x (hp.mem_iff.mpr hx)⟩

theorem Obstruction.bad {w : Rings Colour} (h : Obstruction w) : ¬Good w := by
  obtain ⟨_,_,_,_,_,_,_,hn,c,hc,rfl⟩ := h
  exact fun h' => hn ⟨c,hc,h'⟩

theorem Obstruction.palette {w : Rings Colour} (h : Obstruction w)
    (π : Colour → Colour) (hi : Function.Injective π) : Obstruction (draw π w) := by
  obtain ⟨E,L,R,l,r,t,hb,hn,c,hc,rfl⟩ := h
  refine ⟨E,L,R,l,r,t,hb,hn,π ∘ c, ?_, ?_⟩
  · exact fun x hx y hy e he => hc x hx y hy e (hi he)
  · simp [draw, Function.comp_def]

private theorem lift_perm {A B : Type} (f : A → B) {x y : List B} (h : x.Perm y) :
    ∀ u : List A, u.map f = x → ∃ v, u.Perm v ∧ v.map f = y := by
  induction h with
  | nil => exact fun u e => ⟨u,.refl _,e⟩
  | cons _ _ ih =>
    intro u hu
    obtain ⟨a,s,rfl,rfl,he⟩ := List.map_eq_cons_iff.mp hu
    obtain ⟨v,hv,rfl⟩ := ih s he
    exact ⟨a::v,.cons _ hv,rfl⟩
  | swap x y t =>
    intro u hu
    obtain ⟨a,s,rfl,rfl,he⟩ := List.map_eq_cons_iff.mp hu
    obtain ⟨b,v,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp he
    exact ⟨b::a::v,.swap _ _ _,rfl⟩
  | trans _ _ ih ih' =>
    intro u hu
    obtain ⟨v,hv,e⟩ := ih u hu
    obtain ⟨w,hw,e'⟩ := ih' v e
    exact ⟨w,hv.trans hw,e'⟩

theorem Obstruction.perm {w w' : Rings Colour} (h : Obstruction w) (hp : w.Perm w') :
    Obstruction w' := by
  obtain ⟨E,L,R,l,r,t,hb,hn,c,hc,he⟩ := h
  obtain ⟨v,hv,hv'⟩ := lift_perm (List.map c) hp t he
  refine ⟨E,L,R,l,r,v,hb.perm hv.flatten,?_,c,hc,hv'⟩
  rintro ⟨d,hd,he'⟩
  exact hn ⟨d,hd,fun x hx => he' x ((hv.map _).mem_iff.mp hx)⟩

theorem Obstruction.swap {u v : List Colour} {w : Rings Colour}
    (h : Obstruction ((u ++ v) :: w)) : Obstruction ((v ++ u) :: w) := by
  obtain ⟨E,L,R,l,r,t,hb,hn,c,hc,he⟩ := h
  obtain ⟨s,t,rfl,hs,rfl⟩ := List.map_eq_cons_iff.mp he
  obtain ⟨x,y,rfl,rfl,rfl⟩ := List.map_eq_append_iff.mp hs
  refine ⟨E,L,R,l,r,(y ++ x) :: t, hb.perm (List.perm_append_comm.append_right _),?_,
    c,hc,by simp [draw]⟩
  rintro ⟨d,hd,he'⟩
  apply hn
  refine ⟨d,hd,?_⟩
  simp only [draw, List.map_cons, List.map_append, good_cons] at he' ⊢
  exact ⟨(cyclic_swap _ _).mpr he'.1, he'.2⟩

theorem Obstruction.reverse {u : List Colour} {w : Rings Colour}
    (h : Obstruction (u :: w)) : Obstruction (u.reverse :: w) := by
  obtain ⟨E,L,R,l,r,t,hb,hn,c,hc,he⟩ := h
  obtain ⟨s,t,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp he
  refine ⟨E,L,R,l,r,s.reverse :: t, hb.perm ((List.reverse_perm s).symm.append_right _),?_,
    c,hc,by simp [draw]⟩
  rintro ⟨d,hd,he'⟩
  apply hn
  refine ⟨d,hd,?_⟩
  simpa only [draw, List.map_cons, List.map_reverse, good_cons, cyclic_reverse] using he'

end Proof.Kempe
