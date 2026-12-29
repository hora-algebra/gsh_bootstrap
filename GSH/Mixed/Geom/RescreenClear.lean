module

public import GSH.Mixed.Geom.RescreenLists

@[expose] public section

/-! Preserve the successful pilot reads and failed exclusions at
a physical cut, using the true next marker on the charged prefix. -/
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


open GSH.Mix.Microscopic

structure SamePilot (B : GSH.Orbit.Lamp A) (a : A)
    (t t' : Incidence.Program A M V D b Aux g.d) (cut : Int) : Prop where
  west : SameRay (Compass.ray B a t) (Compass.ray B a t') cut B.k
  east : ∀ u, Next (Compass.ray B a t) cut u ↔ Next (Compass.ray B a t') cut u

namespace SamePilot
variable (pil : SamePilot B R.letter t t' cut)
include pil

theorem read {Z : Ahead p → Prop} {x : Int} {s₀ : Fin n} {Y : D.E.Mark}
    (yes : D.East x cut Z (Compass.ray B R.letter t) s₀ Y) :
    D.East x cut Z (Compass.ray B R.letter t') s₀ Y := by
  obtain ⟨y,u,k⟩ := yes.exactY
  exact ⟨yes.exactX,y,(pil.east _).mp u,k⟩

theorem shows (past : J.shows O x y slot (Compass.ray B R.letter t) cut) :
    J.shows O x y slot (Compass.ray B R.letter t') cut :=
  ⟨past.1,past.2.1,past.2.2.1,pil.read past.2.2.2.1,past.2.2.2.2⟩

end SamePilot

namespace Rescreen
variable (e : Rescreen F t t' miss miss' source anchor center h q)
include e

theorem clear (v : SamePilot B R.letter t t' cut)
    (old : (screen F t miss source anchor h).Clear
      (B:=B) (s:=s) (R:=R) Z (viewAt F t h anchor) source anchor cut) :
    (screen F t' miss' source anchor h).Clear
      (B:=B) (s:=s) (R:=R) Z (viewAt F t' h anchor) source anchor cut := by
  constructor
  · rw [←e.backs]
    exact old.west
  · rw [←e.fronts]
    obtain ⟨s₀,Y,k⟩ := old.east
    exact ⟨s₀,Y,v.read k⟩
  · exact fun m => old.middle (e.symm.middle m)
  · intro i yes
    rw [←e.old_list] at yes
    exact old.early i ((SameRay.west v.west i).mpr yes)
  rw [←e.views,←e.new_list]
  exact old.late

end Rescreen
end
end GSH.Bidding
