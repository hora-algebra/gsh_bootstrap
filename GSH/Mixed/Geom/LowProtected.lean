module

public import GSH.Mixed.Geom.LowMemory

@[expose] public section

/-! A protected narrow low right. Its surviving suffix carries the
same cost guarantee independently of the incoming history type,
and can be used after a hard replacement. -/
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

open GSH.Mix.Runs GSH.Recall GSH.Mixed.Cold
variable {u v u' v' : Tape α M D g.d} {cost center source : Nat}
  {W : Almanac T R s C L D}


theorem NoBulky.sub (h : NoBulky R w a b) (lo : a≤c) (hi : d≤b) :
    NoBulky R w c d := by
  refine ⟨Nat.le_trans hi h.1,?_⟩
  intro X mem bulky
  have := h.2 X mem bulky
  omega

theorem NoBulky.protect (h : NoBulky R w a (a+g.G))
    (cov : OffsetCovariant R) (part : Fragment R w w' 0 (a+g.G))
    (values : SameValues K w y y' 0 (a+g.G))
    (text : t=K.project w T y) (text' : t'=K.project w' T y') :
    Protected R t t' (K.coord w a) (Trial.reach g) := by
  let c := a+Trial.reach g
  let d := a+g.G-g.base
  have room : c+4000*g.base*g.d+2*g.d≤d ∧ d+g.base≤a+g.G := by
    have := g.room
    have := g.thick
    have := Nat.le_mul_of_pos_right g.base g.positive
    unfold d c Trial.reach
    simp only [Nat.mul_assoc] at *
    omega
  have small : Trial.reach g≤g.G := by unfold Trial.reach;omega
  have fixed := h.straight text
  have x := fixed.fix c (by unfold c;omega) (by unfold c;omega)
  have z := fixed.fix d (by unfold c at room;omega) (by omega)
  have eq : K.coord w a+Trial.reach g=K.coord w c := by unfold c at *;omega
  refine ⟨?_,?_⟩
  · rw [text,text',eq]
    exact h.bare.common cov part values (by unfold c;omega) room.1 room.2 (by omega) T
  have endAt := fixed.fix _ (Nat.le_add_right a g.G) (Nat.le_refl _)
  exact (fixed.powerBound text h.bare).sub (Nat.le_refl _) (by omega)

theorem Panel.Actual.protect (yes : U.Actual y)
    (h : NoBulky R w U.run.lo (U.run.hi+g.G))
    (cov : OffsetCovariant R) (part : Fragment R w w' 0 b)
    (values : SameValues K w y y' 0 b)
    (text' : t'=K.project w' T y') (room : U.run.hi+g.G≤b) :
    Protected R t t' U.stop (Trial.reach g) := by
  have := U.leave
  have := U.ok.inner
  have := U.enter
  have := U.ok.run.offset
  have date : U.first≤U.date := Nat.le_trans U.ok.early.2.1 U.ok.early.2.2.1
  have range : U.date+g.G≤b := by omega
  rw [←yes.coords.2.2]
  have text : t=K.project w T y := by obtain ⟨_,_,a⟩ := yes;exact a.project
  exact (h.sub (c:=U.date) (d:=U.date+g.G) (by omega) (by omega)).protect cov
    (part.smaller (Nat.le_refl _) range) (values.narrow range) text text'

theorem Panel.SamePrefix.remaining (same : U.SamePrefix U')
    (held : Protected R t t' U.stop n) :
    Protected R U.rest U'.rest 0 n := by
  conv at held => arg 2;rw [U.text]
  conv at held => arg 3;rw [same.output]
  have z := Protected.strip (v:=U.left++U.frame.emit) held (Nat.le_of_eq U.prefix_size)
  rwa [U.prefix_size,Nat.sub_self] at z

end
end GSH.Mixed.Geom
