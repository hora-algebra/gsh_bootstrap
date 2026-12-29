module

public import GSH.PortBridge.Forms
public import GSH.Mixed.Geom.LowBerth

@[expose] public section

set_option autoImplicit false
namespace GSH.Fixture
noncomputable section
open Mixed Mixed.Geom Mixed.Cold Mixed.PacketSpec
variable {A M V Aux I P : Type} {g : RawScale} {R : Raw A g} {L n b : Nat}
    {p : Param} {U : Beacon.Tables p} {D : Beacon.Ports U n}
    {q : Inquiry (Geom.Symbol A M (Incidence.Record D M V b Aux) g.d) I V}
    {read : q.Reader}


/-- All data accompanying a receiver at an actual right incidence.
The saved state is supplied by the proposal. When a soft receipt is
used, the donor trace retains the entire protected initial section. -/
structure Dock (R : Raw A g) (L : Nat) (forms : Forms D read)
    (ask : Wake.Request read P) (state : read.Display)
    (f : Frame A M (Incidence.Record D M V b Aux × P) g.d)
    (w : Wire A M (Incidence.Record D M V b Aux) P g.d) : Prop where
  valid : f.Admissible L
  clean : Tape.WellFormed L w.bare
  status : f.kind.right
  price : f.payload.1.right.now=state.2
  ready : Wake.Ready L read f.endTrim state
  sign : (Wake.port L read ask).gate.reset f.endTrim f.kind f.payload.1 f.payload.2=state.1
  ticket : ∃ t, Tape.WellFormed L t ∧ forms.right f.endTrim state t f.payload.1.right ∧
    (f.kind.hard=false → Protected R t w.bare 0 (Trial.reach g))

end
end GSH.Fixture

