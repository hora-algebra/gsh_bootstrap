module

public import GSH.Mixed.Geom.PanelBackup

@[expose] public section

/-! On a moving pair, the actual lamp phase, the actual
maximal support and both count arms agree at the raw cut. -/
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

theorem moving (land : Landing A₀ (r.circuit N) W word t base i₀ y ρ f b₀ F)
    (hit : (r.circuit N).Lifted kit
      (High.line R.letter (Tape.letters t)) (plainAt T R t)
      ρ f i₀ z b₀ (basePoint R F base i₀) (F.count R) call₀ display assign slot
      (W.coord word a₀)) :
    OffersWest N W word a₀ ∧ OffersEast N W word a₀ := by
  obtain ⟨_,room,endAt⟩ := land.shifted seat lane flight hit
  obtain ⟨_,_,_,_,_,_,_,_,l,w,_,_,_,_,move,_⟩ := hit
  have pos : (W.coord word a₀:Int)+base=i₀+(a₀:Int) := by
    have := lane.position flight
    omega
  have starts := move.starts
  have finishes := move.finishes
  rw [show i₀+((W.coord word a₀:Int)-i₀)=W.coord word a₀ by omega,
    (land.ages pos).1] at starts
  rw [show i₀+((W.coord word a₀:Int)-i₀)=W.coord word a₀ by omega,
    (land.ages pos).2] at finishes
  have no : (Receiver.long (M:=N) w).inc=none := by rw [Receiver.inc,move.target.name];rfl
  exact ⟨.inr ⟨F,l,_,land.trace.run,by omega,by omega,
    move.source.actual.valid,move.source.actual.high,starts.symm⟩,
    .inr ⟨F,.long w,land.trace.run,by omega,endAt,move.target.valid,no,finishes.symm⟩⟩

end PanelRead
end
end GSH.Fixture

