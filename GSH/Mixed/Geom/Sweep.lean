module

public import GSH.Mixed.Geom.OriginPair

@[expose] public section

/-! Independence of the visible raw supports from the chosen
ordinary candidate. No assumption of a fixed finite distance
to the following natural end is used. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

open Tape
variable {l m r : List (Run α)} {y : Run α → Prior → D}
  {U Z : Panel K w T t} {a b c n n₂ : Nat}
  {B Q X : Group α} {q : List (Group α)} {P : Pins K}
variable {U₀ Z₀ : Panel K w T A.text} {θ : Nat}
variable {G : Run α} {h k d : Nat}

def LiveRun (K : Control R) (w : Word α) (F : Run α) :=
  F.Yes R w (2*K.pre) ∧ K.kind (F.count R)≠.passive

structure RawSweep (K : Control R) (w : Word α) (s : GSH.Sites.Scale)
    (i x h : Nat) : Prop where
  align : s.g=g.d+1
  key : rawKey R w s i
  after : i+20*s.g≤x
  reach : x+h≤i+2*K.pre

theorem LiveRun.length (act : LiveRun K w F) :
    90*g.base≤F.count R ∧ F.lo+90*g.base≤F.hi := by
  have := K.onset _ act.2
  have := Nat.mod_le (F.count R) g.period
  have := act.1.offset
  have := K.wide
  have := g.positive
  have := act.1.inner (by omega)
  have := Nat.le_mul_of_pos_right (F.count R) act.1.positive
  have eq : F.stop R=F.start R+F.count R*F.q := rfl
  omega

namespace RawSweep
variable (sweep : RawSweep K w s i x h) (act : LiveRun K w F)
include sweep act

theorem after_key (reach : x≤F.hi) :
    i<F.lo ∧ x+h+40*K.C*F.q<F.hi ∧ x+h+2*g.d<F.hi := by
  have := sweep.after
  have := sweep.reach
  have first : i<F.lo :=
    Nat.lt_of_not_ge (fun early => act.1.no_key sweep.align early (by omega) sweep.key)
  have := K.scales
  have := K.margins
  have := K.late
  have := g.positive
  have := act.length
  have := Nat.mul_le_mul_left (40*K.C) act.1.small
  rw [show 100*K.C*g.d=100*(K.C*g.d) by rw [Nat.mul_assoc]] at *
  rw [show 40*K.C*g.d=40*(K.C*g.d) by rw [Nat.mul_assoc]] at *
  omega

theorem west (lo : x≤a) (hi : a≤x+h) : F.hi<a ↔ F.hi<x := by
  by_cases below : F.hi<x
  · omega
  have := sweep.after_key act (by omega)
  omega

theorem ordinary (lo : x≤a) (hi : a≤x+h) (no : NoPrefix K w a) :
    (F.hi<x ∧ F.hi<a) ∨ (x<F.lo ∧ a<F.lo) := by
  have := act.length
  by_cases below : F.hi<x
  · exact Or.inl ⟨below,by omega⟩
  have := sweep.after_key act (by omega)
  have later : a<F.lo := Nat.lt_of_not_ge (fun here => by
    have := no.excludes act.1 here
    omega)
  exact Or.inr ⟨by omega,later⟩

theorem east (lo : x≤a) (hi : a≤x+h) (no : NoPrefix K w a) :
    a<F.lo ↔ x<F.lo := by
  have := act.length
  rcases sweep.ordinary act lo hi no with early|late <;> omega

end RawSweep
end
end GSH.Mixed.Geom
