module

public import GSH.Mixed.Geom.GapV

@[expose] public section

/-! The geometric and recorded forms of the V nonintervention
conclusion for the actual high-left witness. -/
set_option autoImplicit false
namespace GSH.Fixture
noncomputable section
open Classical Mixed Mixed.PacketSpec Setup Dispatch Necklaces Terminal
variable {A M V J H E X Y : Type} {T : Avoider.Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {c : Nat}
    {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {L : Orbit.Lamp A} {a : Orbit.Factors L} {clock : Clock D a}
    {C : Equipment S D L.Q} {π : CountClock.Plan J H S.tag}
    {d z reach Ys width margin x y m : Int}

variable {e : Line C a} {k : First e} {r : Level k}
    {i : Int} {b j : Nat}

open CountClock
variable {q u v : Int} {N : r.System Y c}
    {l l' w : N.Arm} {src : N.Sender} {tgt : N.Receiver}
    {α : k.Opening} {β : k.Closing} {γ : k.Label}
    {Aux : Type}

variable {s : GSH.Sites.Scale} {ρ : Pitch r.plan}
    {δ : Int} {F : Geom.Run A} {P : Area k} {reserve : Nat} {letter : A}
    {witness : Defaults D M V}


open Geom Geom.Tape Cold Machine
variable {g : RawScale} {R : Raw A g} {W : Geom.Control R} {pin : Pins W}
    {word word' : Word A} {j₀ i₀ a₀ c₀ n₀ h₀ b₀ : Nat} {C₀ : Code A M}
    {o : Run A → Prior → Incidence.Record D M V b Aux}
    {t : Incidence.Program A M V D b Aux g.d}
    {A₀ : Almanac T R s C₀ h₀ (Incidence.Record D M V b Aux)}
    {Z : Panel W word T t} {Q B : Group A}

namespace PanelRead
variable {base window : Nat} {tag : S.tag}

variable {brief : Option Int} {issued : Option (Incidence.Origin b V)}
    {o' : Run A → Prior → Incidence.Record D M V b Aux}
    {t' : Incidence.Program A M V D b Aux g.d}

open GSH.Pay
variable {H₀ H₁ : Trial.Cut A} {rawPad rawTail : Word A}
    {B' Q' : Group A}
    {ok' : WellFormed h₀ t'} {cmd : Instructions D M V} {req : Dispatch.Lists p}
    {target cost : Nat} {turn : Bool} {slot : Fin n} {d₀ : Int}
    {opt : Fin n → Int → Prop}



theorem PaidV.before {v : Journal A M (Incidence.Record D M V b Aux) g.d}
    (paid : PaidV N A₀ B o Z i₀ c₀ tag β)
    (winner : Bidding.WinningFlight A₀ pin word' o' t' ok' i₀ window base target cost
      turn cmd req clock opt d₀ slot a₀)
    (west : PhysicalWest N pin word' s base a₀ tag)
    (link : Group.ToLow W word a₀ B)
    (port : Portage A₀ pin word' word o t' t i₀ a₀ c₀)
    (ready : West.Ready S s (r.circuit N).step)
    (text : t=Journal.erase v) (here : Attend (A₀.changed v) i₀)
    (pending : Pending v i₀) :
    BeforeV A₀ v i₀ Z.ref.output := by
  have ramp := paid.ramp west link port ready winner.lane.size winner.lane.small
    (by rw [←port.coord];exact winner.lane.position winner.flight)
  exact before_v ramp text here pending

end PanelRead
end
end GSH.Fixture
