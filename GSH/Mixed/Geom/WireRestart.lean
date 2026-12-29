module

public import GSH.Mixed.Geom.WireFrame
public import GSH.Mixed.Geom.WindowNew

@[expose] public section

set_option autoImplicit false
namespace GSH.Fixture
noncomputable section
open Classical Mixed Mixed.PacketSpec Mixed.Cold
namespace EqualEnd
open Cove

open Geom Avoider Incidence
variable {A M V Aux : Type} {p : Param} {U : Beacon.Tables p} {n b d L : Nat}
    {D : Beacon.Ports U n} {T : Action A M V}

open Geom.Tape
open GSH.Dispatch GSH.Recall
variable {g : RawScale} {s : GSH.Sites.Scale} {R : Raw A g} {C : Code A M}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {E I : Type} {K : Dispatch.Service T p}
    {P : Pinning.Config E K.n K.τ}
    {S : Station K P} {num step : Int}
    {reg : Pilot.Registry I num S.F.N}
    {u v x t y t' : Incidence.Program A M V D b Aux g.d}
    {a z c : PortRef A M V D b Aux g.d}
    {f : Frame A M (Record D M V b Aux) g.d}

variable {r₀ : Incidence.Program A M V D b Aux g.d}
    {f' : Frame A M (Record D M V b Aux) g.d}
    {i j h h' : Nat}

variable {o : Dispatch.Out p M V}


open GSH.Settling
variable {q q' : Nat} {post : Option Nat}
namespace Birth
variable (r : Birth F t u v f)
include r


open GSH.Joining

theorem wire {X : Type} {w₀ : Wire A M (Record D M V b Aux) X g.d}
    (text : Wire.bare w₀=t) (wf : WellFormed L t)
    (early : headAt u≤i+s.δ) :
    let start := (template f).script T L
    let z := restart T L f
    ∃ v₀ : Wire A M (Record D M V b Aux) X g.d, Wire.bare v₀=v ∧
       Joining.Anchor F w₀ v₀ start i (endAt u f) ∧
       play T L f v=Joining.openedTape start v₀ ∧ headAt start=z.output := by
  intro start z
  have hist : History L start := ((template f).legal T L (proper r.old.valid)).1
  obtain ⟨v₀,e,anchor⟩ := Joining.wire_anchor F text wf r.old hist early
  refine ⟨v₀,e,anchor,?_,?_⟩
  · rw [←e]
    unfold play Joining.openedTape
    rw [Wire.cut]
  exact width_advance [] _

end Birth
end EqualEnd
end
end GSH.Fixture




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
namespace PaidU
variable (paid : PaidU A₀ B o Z c₀ tag α t' b₀)
include paid

open GSH.Joining

theorem anchor {Q₀ : Type} {w₀ : Wire A M (Incidence.Record D M V b Aux) Q₀ g.d}
    (text : Wire.bare w₀=t) (size : h₀≤80*g.base) :
    let start := (Cove.template Z.frame).script T h₀
    let z := Cove.restart T h₀ Z.frame
    ∃ v₀ : Wire A M (Incidence.Record D M V b Aux) Q₀ g.d, Wire.bare v₀=Z.rest ∧
       Joining.Anchor A₀ w₀ v₀ start c₀ Z.stop ∧
       Cove.play T h₀ Z.frame Z.rest=Joining.openedTape start v₀ ∧ headAt start=z.output ∧
       c₀≤Z.stop+3*g.d := by
  have birth := paid.display.reset A₀ size paid.ready.1
  have early : headAt Z.left≤c₀+s.δ := by
    have := paid.display.past
    unfold Panel.start at this
    omega
  obtain ⟨v₀,e,a,b,d⟩ := birth.wire text paid.ready.1 early
  exact ⟨v₀,e,a,b,d,paid.display.near⟩

end PaidU
end PanelRead
end
end GSH.Fixture

