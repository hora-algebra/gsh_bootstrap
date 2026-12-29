module

public import GSH.Mixed.Geom.ArrivalReserve

@[expose] public section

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




namespace PaidV
open GSH.Relocation
variable {p₀ q₀ z₀ x₀ : Incidence.Program A M V D b Aux g.d}
variable (paid : PaidV N A₀ B o Z i₀ c₀ tag β)
include paid


theorem arrival
    (winner : Bidding.WinningFlight A₀ pin word' o' t' ok' i₀ window base target cost
      turn cmd req clock opt d₀ slot a₀)
    (west : PhysicalWest N pin word' s base a₀ tag)
    (link : Group.ToLow W word a₀ B)
    (port : Portage A₀ pin word' word o t' t i₀ a₀ c₀)
    (ready : West.Ready S s (r.circuit N).step)
    : ArrivalV A₀ t i₀ Z.ref := by
  have ramp := paid.ramp west link port ready winner.lane.size winner.lane.small
    (by rw [←port.coord];exact winner.lane.position winner.flight)
  obtain ⟨_,_,v⟩ := paid.display
  exact ArrivalV.of_ramp port.new ramp v.alone rfl rfl

theorem prepare
    (winner : Bidding.WinningFlight A₀ pin word' o' t' ok' i₀ window base target cost
      turn cmd req clock opt d₀ slot a₀)
    (west : PhysicalWest N pin word' s base a₀ tag)
    (link : Group.ToLow W word a₀ B)
    (port : Portage A₀ pin word' word o t' t i₀ a₀ c₀)
    (ready : West.Ready S s (r.circuit N).step)
    (start : GSH.Relocation.Origin h₀ p₀) (frame : Base h₀ p₀ q₀ i₀)
    (past : t'=p₀++q₀) (room : inwardSpace s g C₀ 400) :
    ∃ v₀, ShortV A₀ p₀ v₀ t i₀ Z.ref :=
  (paid.arrival winner west link port ready).prepare frame start winner.broad past
    port.past port.visible room

theorem delivered
    (e : ShortV A₀ p₀ q₀ t i₀ Z.ref)
    (ready : West.Ready S s (r.circuit N).step)
    (fin : A₀.Final)
    (later : Late A₀ (p₀++(cutSeal q₀).1) (z₀++(cutSeal q₀).1) (headAt p₀) (headAt z₀))
    (pos : i₀+headAt z₀=j₀+headAt p₀) :
    let episode := z₀++(cutSeal q₀).1
    ∃ a, ReceiptV A₀ S (r.circuit N).reg (r.circuit N).step t episode i₀ j₀
      (headAt p₀) (headAt z₀) Z.ref a ∧ a.saved.right=β.1 ∧
      A₀.vData S (r.circuit N).reg (r.circuit N).step episode a.output=
        some (T.act (S.read tag).1.claim (prod T (between episode j₀ (a.haltAt s)))) := by
  intro episode
  obtain ⟨c,k⟩ := e.due (r.circuit N).reg ready fin later pos
  obtain ⟨_,_,v⟩ := paid.display
  refine ⟨c,k,by rw [←k.shift.saved];exact v.saved,?_⟩
  unfold episode
  rw [←k.data,←k.text]
  exact paid.paid

end PaidV
end PanelRead
end
end GSH.Fixture

