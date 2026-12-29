module

public import GSH.Mixed.Geom.LongGuard
public import GSH.Service.Tile

@[expose] public section

/-! A continued aperture preserves the whole history through
the actual next service, both scalar coordinates, and the
whole grid around the offered contact. -/
set_option autoImplicit false
namespace GSH.Bidding
open Mixed Mixed.Cold Mixed.Geom Geom.Tape Mixed.PacketSpec Incidence Beacon
open Avoider Recall Mix.Residues
open scoped Classical
noncomputable section
variable {A M V H Y Aux : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {U : Tables p} {n b d L : Nat} {D : Ports U n}
    {w v : Journal A M (Record D M V b Aux) g.d} {i j h r q z k : Nat}
    {a c : PortRef A M V D b Aux g.d}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {δ x y u v₀ x' y' : Int}
variable {t : Incidence.Program A M V D b Aux g.d} {l m : PortRef A M V D b Aux g.d}
variable {n₀ m₀ : Nat}
variable {source anchor length : Nat} {cut : Int} {vis : Int → Prop}
variable {miss : Nat → Prop}
variable {K : Geom.Control R} {P₀ : Pins K} {word : Word A}
  {data : Run A → Geom.Prior → Record D M V b Aux}
  {start left right finish θ : Nat}
  {W : Timeline T R s C L (Record D M V b Aux)}
variable {ok : Tape.WellFormed L t}
variable {t' : Incidence.Program A M V D b Aux g.d}
  {ok' : Tape.WellFormed L t'} {word' : Word A}
  {data' : Run A → Geom.Prior → Record D M V b Aux}
  {miss' : Nat → Prop} {source' anchor' left' right' : Nat}
  {a' c' m' : PortRef A M V D b Aux g.d}
  {u₀ : Panel K word T t} {u₁ : Panel K word' T t'}

open Dispatch
variable {a₀ : Orbit.Factors B} {C₀ : Dispatch.Clock D a₀}
  {d₀ j₀ : Int} {J : Instructions D M V} {Q : Fin n → Int → Prop}
  {O : Dispatch.Lists p} {I : Type} {P : Path (F.line t)} {W₀ : Intervals length}
  {post : Option Nat} {book : GSH.Control.Book I} {turn : Bool}
  {input output : V} {action : HAction p M V} {span : Nat → Prop}

variable {window origin leftAt rightAt : Nat}
  {slot : Fin n} {rawPad rawTail : Word A}
variable {H₀ L₀ : Trial.Cut A}

variable {E : Type} {service : Dispatch.Service T p}
    {config : Pinning.Config E service.n service.τ} {S : Dispatch.Station service config}
    {center : Nat}

structure Remembered (F : Almanac T R s C L (Record D M V b Aux))
    (t t' : Incidence.Program A M V D b Aux g.d) (source center θ : Nat) : Prop where
  old : WellFormed L t
  new : WellFormed L t'
  site : Alive (F.line t) source
  visit : (F.actual t old).Arrival source center θ ((F.line t).next source)
  past : SamePast t t' (center+Trial.reach g)
  time : (F.line t).next source≤center+Trial.reach g
  other : (F.line t).next source<(F.line t').bound

namespace Remembered
variable (yes : Remembered F t t' source center θ)
include yes

theorem through : SamePast t t' ((F.line t).next source) :=
  yes.past.shorter yes.time

theorem passed : center+s.δ+400*s.R≤(F.line t).next source := by
  have := Nat.le_trans yes.visit.above yes.visit.visible.after
  unfold GSH.Sites.front at this
  exact Nat.le_trans (Nat.le_add_right ..) this

theorem entry : (F.line t).site ((F.line t).next source) :=
  (F.line t).next_site yes.visit.visible.live

theorem common (ready : F.highOK S t source) : F.SmoothCommon S t t' source :=
  ⟨ready,yes.new,yes.through.smooth R.letter,yes.other⟩

theorem zeta (ready : F.highOK S t source) : F.zeta t source=F.zeta t' source := by
  unfold Almanac.zeta
  rw [(yes.common ready).scalar]

theorem grid_nat (early : i≤center+294*s.R) : F.grid t i=F.grid t' i := by
  have step := yes.passed
  exact Timeline.settled_grid (A:=F.actual t yes.old) (B:=F.actual t' yes.new)
    (P:=F.P) (o:=F.o t) (o':=F.o t') (p:=center) yes.through
    yes.visit.visible.live rfl rfl yes.entry (by omega) early

theorem grid_int (lo : 0≤x) (hi : x≤(center:Int)+294*s.R) :
    F.grid t x=F.grid t' x := by
  rw [←Int.toNat_of_nonneg lo]
  exact yes.grid_nat (by omega)

theorem signal (early : i+10*g.d<center+Trial.reach g) :
    observed T R t i=observed T R t' i := yes.past.observed T R early

theorem clear (early : i≤center) :
    (observed T R t i).2=none ↔ (observed T R t' i).2=none := by
  have := F.space.facts
  have := yes.passed
  have := yes.time
  rw [yes.signal (by omega)]

end Remembered
end
end GSH.Bidding

