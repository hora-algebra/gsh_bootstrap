module

public import GSH.Mixed.Geom.EastGround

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
variable {base window₁ : Nat} {tag : S.tag}

variable {brief : Option Int} {issued : Option (Incidence.Origin b V)}
    {o' : Run A → Prior → Incidence.Record D M V b Aux}
    {t' : Incidence.Program A M V D b Aux g.d}

open GSH.Pay
variable {H₀ H₁ : Trial.Cut A} {rawPad rawTail : Word A}
    {B' Q' : Group A}
    {ok' : WellFormed h₀ t'} {cmd : Instructions D M V} {req : Dispatch.Lists p}
    {target cost : Nat} {turn : Bool} {slot : Fin n} {d₀ : Int}
    {opt : Fin n → Int → Prop}


open GSH.Bidding
variable {west east : Nat}
  {a' c' : PortRef A M V D b Aux g.d}
  {Z₁ : Panel W word T t}
  {Z₂ : Panel W word' T t'}


open EqualEnd Settling
variable {q₁ q₂ q₃ : Nat} {post : Option Nat} {slack : Nat}

open Mixed.Cold.PortPack
variable {t₀ u₀ r₀ : Incidence.Program A M V D b Aux g.d}
    {budget₀ : Nat}

namespace PaidU
variable (paid : PaidU A₀ B o Z (W.coord word west) tag α t' (W.coord word' east))
include paid

open GSH.Joining
variable {E₀ : Type} {w₀ : Wire A M (Incidence.Record D M V b Aux) E₀ g.d}

theorem soft_anchor (text : Wire.bare w₀=t) (size : h₀≤80*g.base)
    (history : History h₀ r₀) (soft : Z.frame.kind.hard=false) :
    let start := r₀++Z.frame.emit
    let z := Cove.name r₀ Z.frame
    ∃ v₀ : Wire A M (Incidence.Record D M V b Aux) E₀ g.d, Wire.bare v₀=Z.rest ∧
       Joining.Anchor A₀ w₀ v₀ start (W.coord word west) Z.stop ∧
       start++(cutSeal Z.rest).1=Joining.openedTape start v₀ ∧ headAt start=z.output ∧
       W.coord word west≤Z.stop+3*g.d := by
  intro start z
  have birth := paid.display.reset A₀ size paid.ready.1
  have early : headAt Z.left≤W.coord word west+s.δ := by
    have := paid.display.past
    unfold Panel.start at this
    omega
  have hist : History h₀ start :=
    ⟨history.1.append (.emit birth.old.valid),by
      simp only [start,seals_append,history.2,Frame.seals_emit,soft,Bool.false_eq_true,ite_false]⟩
  obtain ⟨v₀,e,anchor⟩ := Joining.wire_anchor A₀ text paid.ready.1 birth.old hist early
  refine ⟨v₀,e,anchor,?_,Cove.width_advance r₀ Z.frame,paid.display.near⟩
  rw [←e]
  unfold Joining.openedTape
  rw [Wire.cut]


variable (link : Group.ToHigh W word B west)
    (band : Trial.EastBand pin word west)
    (twin : TwinSuffix T W word word' west east o o' t t')
    (size : h₀≤80*g.base)
    (fin : A₀.Final) (last : Boundary.AtLast A₀)
    (laws : Laws T)
    (source : EastDonor A₀ t₀ t' i₀ (W.coord word' east) budget₀ (S.east tag).2)
    (room : inwardSpace s g C₀ (PortPack.scope budget₀))
include link band twin size fin last laws source room

theorem hard_trail :
    Follow.EastTrail A₀ t₀ t' t (Z.left++Z.frame.emit++(cutSeal Z.rest).1)
      (Cove.play T h₀ Z.frame Z.rest) i₀ (W.coord word west) (W.coord word' east)
      Z.stop (Cove.restart T h₀ Z.frame).output budget₀ := by
  have birth := paid.display.reset A₀ size paid.ready.1
  have hist : History h₀ ((Cove.template Z.frame).script T h₀) :=
    ((Cove.template Z.frame).legal T h₀ (Cove.proper birth.old.valid)).1
  exact paid.trail link band twin size fin last laws source room hist.1 (Cove.width_advance [] _)

theorem soft_trail (history : WellFormed h₀ r₀) :
    Follow.EastTrail A₀ t₀ t' t (Z.left++Z.frame.emit++(cutSeal Z.rest).1)
      (r₀++Z.frame.emit++(cutSeal Z.rest).1) i₀ (W.coord word west) (W.coord word' east)
      Z.stop (Cove.name r₀ Z.frame).output budget₀ := by
  have birth := paid.display.reset A₀ size paid.ready.1
  exact paid.trail link band twin size fin last laws source room
    (history.append (.emit birth.old.valid)) (Cove.width_advance r₀ _)

end PaidU
end PanelRead
end
end GSH.Fixture
