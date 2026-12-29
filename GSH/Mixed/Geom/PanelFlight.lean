module

public import GSH.Mixed.Geom.PanelMove

@[expose] public section

/-! The short families supply direct mixed count readings
at their actual raw contacts. -/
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

open Startup High
variable {window base : Nat} {ok : WellFormed h₀ t}
    {cmd : Station.Calls p M V X K.n} {family : High.Family K.n}
    {call₀ : Dispatch.Call p M V} {slot : Fin n} {bit : Bool}
    {screen : Mix.Tiles.Grid} {role : Physical.Role K.n}
    {display : Int → Prop} {f : High.Line A}
    {kit : Wiring.Harness C r.plan} {assign : S.tag → Int → Int → Y}

namespace PanelRead
variable (seat : Startup.Seated W A₀ (r.circuit N))
    (lane : InLane (A₀.actual t ok) W word o window base i₀)
    (flight : Flight seat.pins word s base a₀)
include lane flight

theorem near (span : Startup.nearSpan S i₀ (W.coord word a₀)) :
    OffersWest N W word a₀ ∧ a₀≤base+100*s.R := by
  have := seat.fits.width
  have := lane.size_bound
  have := lane.position flight
  have := flight.margin
  unfold nearSpan at span
  have short : a₀≤base+100*s.R := by omega
  obtain ⟨i,key,l,r⟩ := lane.sweep (x:=100*s.R) (Nat.le_refl _)
  exact ⟨.inl ⟨s,i,key.align,key.key,by omega,by omega⟩,short⟩

theorem away (hit : (r.circuit N).Away cmd call₀ (High.line R.letter (Tape.letters t)) (plainAt T R t)
      (aliveAt t) screen i₀ z family display slot (W.coord word a₀)) :
    OffersWest N W word a₀ ∧ OffersEast N W word a₀ := by
  obtain ⟨_,_,_,real,_⟩ := hit.1
  have span := nearSpan.of_left real.2.2.2.2.2.1.1
  rw [Int.toNat_natCast] at span
  obtain ⟨west,short⟩ := near seat lane flight span
  have := flight.margin
  exact ⟨west,.inl (lane.no_prefix (by omega) short (seat.no_prefix hit.2 (by omega)))⟩

end PanelRead
end
end GSH.Fixture

