module

public import GSH.Mixed.Geom.Sharp

@[expose] public section

/-! Raw physical hypotheses needed specifically for confining marks.
A shifted arm fixes its own long power. An extra right uses a long
prefix but need not be at an aligned phase. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

variable {a b : Nat} {G : Run α} {B : Group α} {P : Pins K}

structure Shifted (P : Pins K) (w : Word α) (a : Nat) (F : Run α) : Prop where
  support : F.Yes R w (2*K.pre)
  past : F.start R+30*g.d ≤ a
  live : a≤F.hi
  early : a<F.pos R (2*g.base)
  legal : P.Legal F a

inductive PriorShape (P : Pins K) (w : Word α) (a : Nat) : Prop where
  | ordinary {s : GSH.Sites.Scale} {i : Nat} : s.g=g.d+1 → rawKey R w s i →
      a+2*g.d≤i+2*K.pre → i+20*s.g+30*g.d≤a → PriorShape P w a
  | shifted {F : Run α} : Shifted P w a F → PriorShape P w a

structure LeftTest (P : Pins K) (w : Word α) (a : Nat) : Prop where
  shape : PriorShape P w a
  clean : P.lamp.clean (line R.letter w) a

inductive NextShape (P : Pins K) (w : Word α) (b : Nat) : Prop where
  | ordinary : NoPrefix K w b → NextShape P w b
  | extra {F : Run α} : F.Yes R w 0 → F.lo≤b → b+2*g.d≤F.hi →
      F.hi<b+1502*g.base*F.q → P.Legal F b → NextShape P w b

structure RightTest (P : Pins K) (w : Word α) (b : Nat) : Prop where
  shape : NextShape P w b
  reject : P.lamp.reject g.d 0 (line R.letter w) b
  virtual : P.lamp.virtualPast g.d (line R.letter w) b

theorem Shifted.incoming (h : Shifted P w a F) : Incoming K w a := by
  have := h.past
  have := h.support.offset
  exact .shifted h.support (by omega) h.live h.early

theorem PriorShape.incoming (h : PriorShape P w a) : Incoming K w a := by
  cases h with
  | shifted e => exact e.incoming
  | ordinary align key lo hi => exact .ordinary align key lo (by omega)

theorem LeftTest.incoming (h : LeftTest P w a) : Incoming K w a := h.shape.incoming

theorem RightTest.outgoing (h : RightTest P w b) : Outgoing K w b := by
  cases h.shape with
  | ordinary no => exact .short no
  | extra yes lo hi early _ => exact .extra yes.support lo hi early

theorem RightTest.permitted (h : RightTest P w b) (yes : F.Yes R w L)
    (lo : F.lo≤b) (hi : b+40*K.C*F.q≤F.hi) : P.Strong F b := by
  cases h.shape with
  | ordinary no =>
    have := no.excludes yes lo
    omega
  | @extra G ok l r _ legal =>
    have := K.wide
    have := K.setup
    have := Nat.le_mul_of_pos_right (40*K.C) yes.positive
    have eq := ok.unique yes (by omega)
    subst G
    exact P.permitted yes legal

end
end GSH.Mixed.Geom
