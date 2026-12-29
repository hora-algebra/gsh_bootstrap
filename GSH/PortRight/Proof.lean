module

public import GSH.PortPaper.Launch
public import GSH.Mixed.Geom.RangeSelect

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {A M V Aux : Type} {g : RawScale} {R : Raw A g}
    {C : Code A M} {s : GSH.Sites.Scale} {L n b : Nat}
    {p : Param} {U : GSH.Beacon.Tables p} {D : GSH.Beacon.Ports U n}
    {T : Action A M V}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {J : Dispatching F} {E : Ledger F}
    {a c z : PortRef A M V D b Aux g.d}
    {t t' x y v u : Incidence.Program A M V D b Aux g.d}
    {w : Journal A M (Record D M V b Aux) g.d}
    {i j k l m r q : Nat}
    {d : Bid p M V} {o : Ticket p M V}

open Journal Hot

open GSH.Bidding
variable {S S₁ : RegisterState A M V D b Aux g.d}
    {A₀ A₁ : Solicits p} {δ δ' : Int}
    {h : Replacement p} {m₀ : Mandate p M V}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {W : Lens} {y₀ q₀ r₀ : Int} {brief : Option Int}
    {cut : Nat} {t₀ : Int}


namespace PortRight
open PortFront
open PortLift Dossier PortProbe Bulletin PortPack
variable {v₀ v₁ v₂ : V}

variable {u₀ u₁ rest : Incidence.Program A M V D b Aux g.d}
    {k₀ k₁ : Nat} {ω : Incidence.Closing D M V} {π : LowPlan p M V}
    {name : VName p}

/-- The actual right argument starts just after the output delimiter.
The width comes from letter projection, not symbol count. -/
structure Stage (c : PortRef A M V D b Aux g.d)
    (u rest : Incidence.Program A M V D b Aux g.d) (k : Nat) : Prop where
  width : c.output=headAt u
  trim : c.data.val.endTrim.val=k
  output : Finished (u++rest) c.output c.kind c.data.val.endTrim c.saved rest

namespace Stage
variable (e : Stage c u rest k)
include e

theorem coord : c.right=headAt u+(k:Int) := by
  rw [PortRef.right,e.width,e.trim]

theorem picked (ok : WellFormed L (u++rest))
    (know : c.Known L (u++rest)) (F : Almanac T R s C L (Record D M V b Aux)) :
    (F.line (u++rest)).pick c.output=
      min (headAt u+Tape.prospect s k rest) (F.stop (u++rest)) := by
  obtain ⟨l,f,r,h,_,out,_⟩ := Spot.installed (A:=F.actual _ ok) know
  have o : Finished (u++rest) (endAt l f) f.kind f.endTrim f.payload r := h.output
  have := F.length_pos
  obtain ⟨_,_,trim,_,rfl⟩ := o.same e.output ok h.active know.long.2.2 (by omega) (by omega)
  have eq : Geom.post s l f rest=headAt u+Tape.prospect s k rest := by
    rw [Geom.post,atCenter,locate,←trim,e.trim,out,e.width]
    unfold GSH.Sites.place Tape.prospect; omega
  have facts := h.geometry
  rw [←out,←eq]
  exact h.first_complete (by omega) (by omega)

end Stage

end PortRight
end
end GSH.Mixed.Cold

