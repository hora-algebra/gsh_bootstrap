module

public import GSH.PortBridge.Dock
public import GSH.PortFront.Run

@[expose] public section

set_option autoImplicit false
namespace GSH.Fixture
noncomputable section
open Mixed Mixed.Geom Mixed.Cold Mixed.PacketSpec
variable {A M V Aux I P : Type} {g : RawScale} {R : Raw A g} {L n b : Nat}
    {p : Param} {U : Beacon.Tables p} {D : Beacon.Ports U n}
    {q : Inquiry (Geom.Symbol A M (Incidence.Record D M V b Aux) g.d) I V}
    {read : q.Reader}


/-- The unambiguous opening information at any actual sender. -/
structure Quay (R : Raw A g) (s : GSH.Sites.Scale) (L : Nat) (forms : Forms D read)
    (state : read.Display)
    (f : Frame A M (Incidence.Record D M V b Aux × P) g.d)
    (w : Wire A M (Incidence.Record D M V b Aux) P g.d) : Prop where
  valid : f.Admissible L
  clean : Tape.WellFormed L w.bare
  status : f.kind.left
  ready : Wake.Supported L read state
  ticket : ∃ G prior, forms.left G prior state f.payload.1.left ∧
    PortFront.First s (f.mapPayload Prod.fst) (PortFront.take s M V Aux D b R G prior)

end
end GSH.Fixture

