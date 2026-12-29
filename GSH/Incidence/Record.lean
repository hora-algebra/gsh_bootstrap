module

public import GSH.Dispatch.Plans
public import GSH.Mixed.Geom.Symbol

@[expose] public section

/-!
The raw payload of a closing symbol in §27.1. The value of b
bounds a representative of a single projected position, in
letters, and the absolute displacement of a long source from
the aligned entrance. A status bit per orientation lives in
Geom.Kind. Unused fields may carry arbitrary fixed defaults.

Aux is for the result tables on the bounded offsets of §13.6.
No self-reference to a control state occurs in these types.
-/
set_option autoImplicit false
namespace GSH.Incidence
open Mixed Mixed.PacketSpec
open scoped Classical
noncomputable section

variable {A M V Aux : Type} {T : Avoider.Action A M V}
    {p : Param} {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {b : Nat}

structure Opening (D : Beacon.Ports U n) (V : Type) where
  u : Color p
  weak : Color p
  pilot : D.W.Raw
  claim : V

structure Closing (D : Beacon.Ports U n) (M V : Type) where
  packet : RightPacket p M V
  weak : Color p
  mask : Mask p
  pilot : D.E.Raw
  /-- Immediate post-port value, independent of packet.y at the later target. -/
  now : V

structure Gap (b : Nat) where
  span : Fin (b+1)
  exact : Bool

structure Origin (b : Nat) (V : Type) where
  shift : Fin (2*b+1)
  claim : V

def Origin.offset (o : Origin b V) : Int := (o.shift.val:Int)-b

structure Record (D : Beacon.Ports U n) (M V : Type) (b : Nat) (Aux : Type) where
  left : Opening D V
  right : Closing D M V
  y : Option (Gap b)
  x : Option (Gap b)
  source : Option (Origin b V)
  extra : Aux

abbrev Program (A M V : Type) (D : Beacon.Ports U n) (b : Nat) (Aux : Type)
    (d : Nat) := Geom.Tape A M (Record D M V b Aux) d

open Stages (listed_inj)

theorem Opening.listed (D : Beacon.Ports U n) (hv : Listed V) :
    Listed (Opening D V) := by
  apply listed_inj ((color p).prod ((color p).prod ((Beacon.View.listed _ _).prod hv)))
    (fun a => (a.u,a.weak,a.pilot,a.claim))
  rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩
  simp

theorem Closing.listed (D : Beacon.Ports U n) (hm : Listed M) (hv : Listed V) :
    Listed (Closing D M V) := by
  apply listed_inj ((rightPacket p hm hv).prod
    ((color p).prod ((PacketSpec.mask p).prod ((Beacon.View.listed _ _).prod hv))))
    (fun a => (a.packet,a.weak,a.mask,a.pilot,a.now))
  rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩
  simp

theorem Gap.listed (b : Nat) : Listed (Gap b) := by
  apply listed_inj ((Listed.fin _).prod bools) (fun a => (a.span,a.exact))
  rintro ⟨_,_⟩ ⟨_,_⟩
  simp

theorem Origin.listed (b : Nat) (hv : Listed V) : Listed (Origin b V) := by
  apply listed_inj ((Listed.fin _).prod hv) (fun a => (a.shift,a.claim))
  rintro ⟨_,_⟩ ⟨_,_⟩
  simp

theorem Record.listed (D : Beacon.Ports U n) (b : Nat)
    (hm : Listed M) (hv : Listed V) (ha : Listed Aux) :
    Listed (Record D M V b Aux) := by
  apply listed_inj ((Opening.listed D hv).prod ((Closing.listed D hm hv).prod
    ((Gap.listed b).opt.prod ((Gap.listed b).opt.prod (((Origin.listed b hv).opt).prod ha)))))
    (fun a => (a.left,a.right,a.y,a.x,a.source,a.extra))
  rintro ⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩
  simp

end
end GSH.Incidence
