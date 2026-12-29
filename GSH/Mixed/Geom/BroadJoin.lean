module

public import GSH.Mixed.Geom.BroadSeam

@[expose] public section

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

variable {center bound cost : Nat}


open GSH.Relocation

namespace Spliced
variable (sp : Spliced F P₀ word word' data' t t' source leftAt rightAt θ)
include sp

theorem forward :
    K.coord word' rightAt+Trial.reach g≤headAt t' ∧
    PowerBound R t' (K.coord word' rightAt) (K.coord word' rightAt+Trial.reach g) := by
  have fixed := sp.assessed.high.high.straight
  have last := fixed.fix _ (Nat.le_add_right rightAt (Trial.reach g)) (Nat.le_refl _)
  have raw : Bare R word' rightAt (rightAt+g.G) (4000*g.base) := sp.east.guard
  have text := sp.west.text
  have yes := fixed.powerBound text (raw.inside (Nat.le_refl _) (by unfold Trial.reach;omega))
  have span := (K.coord_mono word' fixed.live).1
  rw [Control.coord_last text] at span
  rw [show K.coord word' (rightAt+Trial.reach g)=K.coord word' rightAt+Trial.reach g by omega]
    at yes
  exact ⟨by omega,yes⟩

variable {t₂ : Incidence.Program A M V D b Aux g.d}

theorem broad
    (prior : Broad F t source (K.coord word leftAt))
    (donor : Broad F t₂ source' center)
    (roles : RoleSeam L t' t₂ (K.coord word' rightAt) center source source') :
    Broad F t' source (K.coord word' rightAt) := by
  rw [sp.west.coord] at prior
  exact prior.seamed donor sp.west.past sp.west.new sp.west.live sp.west.site roles
    sp.forward.1 sp.forward.2

end Spliced
end
end GSH.Bidding

