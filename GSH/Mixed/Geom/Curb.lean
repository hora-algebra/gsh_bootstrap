module

public import GSH.Mixed.Geom.BatchText

@[expose] public section

/-! The guard limits the first unknown input. Only a
run without deletion can have its input moved by that
uncertainty. Its own output does not move. -/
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
variable {P : Pins K} {e : Nat} {l' r' : List (Run α)}

variable {p' : Prior} {F' G' : Run α} {t' : Tape α M D g.d}
  {A' : Timeline T R s C L D} {U' : Panel K w' T t'} {z' : Nat}


def curb (g : RawScale) := 1502*g.base*g.d
def inward (g : RawScale) := 1600*g.base*g.d
def shelter (g : RawScale) := 5700*g.base*g.d

theorem allowances (g : RawScale) :
    curb g+50*g.d≤inward g ∧
    inward g+4000*g.base*g.d+50*g.d≤shelter g ∧
    shelter g+4000*g.base*g.d+50*g.d≤g.G ∧
    100*g.base+50*g.d≤curb g := by
  have := g.room
  have := g.thick
  have := g.positive
  have := Nat.le_mul_of_pos_right g.base g.positive
  unfold curb inward shelter
  simp only [Nat.mul_assoc] at *
  omega

structure Bank (K : Control R) (w : Word α) (a : Nat) : Prop where
  wide : a+g.G≤w.length
  bare : Bare R w a (a+g.G) (4000*g.base)
  stop : ∀ F : Run α, F.Yes R w (2*K.pre) → F.lo≤a → F.hi≤a+curb g

theorem _root_.GSH.Mixed.Trial.EastBand.bank (h : Trial.EastBand P w a) : Bank K w a := by
  refine ⟨h.ahead,h.guard,?_⟩
  intro F yes lo
  have := K.margins
  have := Nat.mul_le_mul_left (1502*g.base) yes.small
  cases h.right.shape with
  | ordinary no =>
    have := no.excludes yes lo
    have := Nat.mul_le_mul_right F.q (show 40*K.C≤1502*g.base by omega)
    unfold curb
    omega
  | @extra G good start room early _ =>
    by_cases late : a+2*g.d≤F.hi
    · have e := good.unique yes (by omega)
      subst G
      unfold curb
      omega
    have := allowances g
    omega

namespace Bank
variable (h : Bank K w a)
include h

theorem narrow (ok : F.Yes R w (2*K.pre)) (lo : a<F.lo) (near : F.lo≤a+inward g) :
    F.count R<4000*g.base ∧ F.hi+20*g.d≤a+shelter g := by
  have := K.wide
  have := g.positive
  have := allowances g
  have := ok.small
  have := ok.offset
  have := h.bare.overlap ok (by omega)
  have fit := Nat.mul_le_mul_left (4000*g.base) ok.small
  refine ⟨?_,by omega⟩
  apply Nat.lt_of_not_ge
  intro large
  exact h.bare.aligned ok (by omega) (i:=0) (by omega) (by rw [Run.pos_zero];omega)
    (by unfold Run.pos;rw [Nat.zero_add];omega)

theorem small (ok : F.Yes R w (2*K.pre)) (lo : a<F.lo) (near : F.lo≤a+inward g) :
    F.count R<g.period := by
  have := K.scales
  have := h.narrow ok lo near
  omega

end Bank
end
end GSH.Mixed.Geom
