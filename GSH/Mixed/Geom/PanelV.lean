module

public import GSH.Mixed.Geom.PanelClaim

@[expose] public section

/-! Numerical high-to-low recovery for the exact unilateral labels,
including every legal substitution of the physical right suffix. -/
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


structure PaidV (N : r.System Y c)
    (A₀ : Almanac T R s C₀ h₀ (Incidence.Record D M V b Aux))
    (B : Group A) (o : Run A → Prior → Incidence.Record D M V b Aux)
    (Z : Panel W word T t) (i₀ c₀ : Nat) (tag : S.tag) (β : k.Closing) : Prop where
  display : ∃ brief issued, SingleV k B o Z h₀ c₀ β brief issued
  paid : A₀.vData S (r.circuit N).reg (r.circuit N).step t Z.ref.output=
    some (T.act (S.read tag).1.claim (prod T (between t i₀ (Z.ref.haltAt s))))

theorem paid_v
    (winner : Bidding.WinningFlight A₀ pin word' o' t' ok' i₀ window base target cost
      turn cmd req clock opt d₀ slot a₀)
    (west : PhysicalWest N pin word' s base a₀ tag)
    (low : LowRight N W H₁ Q w β)
    (data : PanelRead N W witness o)
    (fit : Almanac.Sufficient k.lens A₀)
    (ready : West.Ready S s (r.circuit N).step)
    (cap : k.cap≤b) (width : b≤h₀) (positive : 0<h₀)
    (hard : A₀.Final) (wf : WellFormed h₀ t)
    (values : WestData W word' a₀ o' o)
    (text : t=W.project (winner.raw.join rawPad rawTail) T o)
    (pads : Iter R.pad rawPad) (east : Trial.East R H₁ rawTail) :
    ∃ (Q' : Group A) (Z : Panel W (winner.raw.join rawPad rawTail) T t) (c₀ : Nat),
      Trial.EastLow W (winner.raw.join rawPad rawTail) H₁.b (winner.raw.resume rawPad) Q Q' ∧
      Group.ToLow W (winner.raw.join rawPad rawTail) a₀ Q' ∧
      Portage A₀ pin word' (winner.raw.join rawPad rawTail) o t' t i₀ a₀ c₀ ∧
      PaidV N A₀ Q' o Z i₀ c₀ tag β := by
  have band := winner.arms.sent rawPad rawTail
  obtain ⟨Q',lit,link,y⟩ := low.receive pads east winner.raw pin.covariant
  have part := winner.raw.western R rawPad rawTail
  have moved := west.splice part
  obtain ⟨α,name⟩ := low.named
  refine ⟨Q',?_⟩
  have place := winner.lane.position winner.flight
  rcases moved.select lit.east.good link with short | ⟨l,γ,valid,label,age,first,same,lead,onset⟩
  · obtain ⟨Z,c₀,owed,dep⟩ := data.received_short fit winner.lane.size positive text band link
      lit.east.good low.valid name y short
    have port := winner.lane.portage winner.flight winner.assessed.high hard wf
      part values band.left text dep
    exact ⟨Z,c₀,lit,link,port,⟨_,_,owed⟩,
      moved.short owed link band port ready fit width winner.lane.small
        (by rw [←port.coord];exact place)⟩
  obtain ⟨Z,c₀,owed,dep⟩ := data.received_long fit winner.lane.size positive text band link
    lit.east.good low.valid name y valid label age
  have port := winner.lane.portage winner.flight winner.assessed.high hard wf
    part values band.left text dep
  exact ⟨Z,c₀,lit,link,port,⟨_,_,owed⟩,PhysicalWest.long owed port cap first
    (by rw [←port.coord];exact place) same lead (by
      have := A₀.space.large
      have := A₀.space.facts
      have := lit.east.good.1.offset
      have := lit.east.good.1.small
      omega)⟩

end PanelRead
end
end GSH.Fixture
