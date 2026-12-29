module

public import GSH.Wake.Berth
public import GSH.Incidence.Record

@[expose] public section

/-! Abstract bilateral tickets for the count controller. Neither
field tests the completion of the actual padded word. -/
set_option autoImplicit false
namespace GSH.Fixture
noncomputable section
open GSH.Mixed GSH.Mixed.PacketSpec GSH.Mixed.Cold
variable {A M V Y I : Type} {n d : Nat} {p : Param}
    {U : GSH.Beacon.Tables p} {D : GSH.Beacon.Ports U n}
    {q : Inquiry (Geom.Symbol A M Y d) I V}

structure Forms (D : GSH.Beacon.Ports U n) (read : q.Reader) where
  left : Geom.Run A → Geom.Prior → read.Display → Incidence.Opening D V → Prop
  right : Fin (3*d+1) → read.Display → Geom.Tape A M Y d → Incidence.Closing D M V → Prop

namespace Forms
variable {read : q.Reader}

structure Plenty (forms : Forms D read) (L : Nat)
    (adjust : Incidence.Closing D M V → V → Incidence.Closing D M V) : Prop where
  west : ∀ G prior state, Wake.Supported L read state → ∃ α, forms.left G prior state α
  east : ∀ shift state t, Geom.Tape.WellFormed L t →
    ∃ ω, forms.right shift state t (adjust ω state.2)

end Forms
end
end GSH.Fixture

