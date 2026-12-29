module

public import GSH.Mixed.Geom.LateSight
public import GSH.Mixed.Geom.LowProbe

@[expose] public section

/-! Availability of the longer preview in a literal factor.
The high case uses the full thickness of the protected strip.
A single low age by itself need not violate that protection. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

open Tape
variable {l m r : List (Run α)} {y : Run α → Prior → D}
  {U Z : Panel K w T t} {a b c n n₂ : Nat}
  {B Q X : Group α} {q : List (Group α)}

variable {G H : Run α} {d k : Nat} {w' w'' : Word α} {y' : Run α → Prior → D}

structure Arrival (K : Control R) (w : Word α) (F : Run α) (a : Nat) : Prop where
  yes : F.Yes R w (2*K.pre)
  early : F.lo≤a
  expose : a+98*g.base≤F.stop R

inductive Horizon (K : Control R) (w : Word α) (a b : Nat) : Prop where
  | last (endAt : w.length=b)
  | high (c m : Nat) (start : a≤c) (test : Bare R w c b m)
      (wide : c+m*g.d+g.base≤b)
  | low (G : Run α) (yes : G.Yes R w (2*K.pre)) (start : a<G.lo)
      (expose : G.lo+g.base≤b)

theorem Group.Good.arrival (h : Q.Good K w) (exposed : 98*g.base≤Q.y) :
    Arrival K w Q.run (Q.last R) := by
  have := h.bounds
  have := h.right_length
  have := Nat.le_mul_of_pos_right Q.y h.1.positive
  exact ⟨h.1,by omega,by omega⟩

theorem Group.Good.horizon (h : Q.Good K w) (exposed : 98*g.base≤Q.x)
    (start : a<Q.run.lo) : Horizon K w a (Q.first R) :=
  .low _ h.1 start (h.onset exposed).1

namespace Arrival
variable (h : Arrival K w F a) (edge : Horizon K w a b)
include h edge

theorem room : F.stop R+K.look≤b ∨ b=w.length := by
  have := K.look_size
  have := K.wide
  have := g.positive
  have := h.early
  have := h.yes.inner (by omega)
  cases edge with
  | last endAt => exact Or.inr endAt.symm
  | high c m start test wide =>
    have := test.overlap h.yes (by omega)
    omega
  | low G yes start expose =>
    have := h.yes.ordered yes (by omega) (by unfold Run.Before;omega)
    omega

theorem preview (inside : b≤w.length) (p : Prior) :
    F.plan K w p=F.plan K (w.take b) p := by
  rcases h.room edge with room|rfl
  · have := h.early
    have := h.expose
    have := g.thick
    exact (Fragment.take R inside).near_plan (by omega) (by omega) room p
  rw [List.take_length]

theorem read (inside : b≤w.length) (p : Prior) (T : Action α M V) (value : D) :
    F.after K w p=F.after K (w.take b) p ∧
      F.frame K w p T value=F.frame K (w.take b) p T value := by
  simp only [Run.after,Run.output,Run.frame,Run.initial,Run.terminal,
    Run.deleted,h.preview edge inside p,and_self]

end Arrival
end
end GSH.Mixed.Geom
