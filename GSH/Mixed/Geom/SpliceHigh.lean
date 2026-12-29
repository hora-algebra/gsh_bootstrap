module

public import GSH.Mixed.Geom.Portage

@[expose] public section

/-! A real west and any legal high east give the full
assessment at their common contact. The east may be the
right-hand side of the original high itself. -/
set_option autoImplicit false
namespace GSH.Bidding
open Mixed Mixed.Cold Mixed.Geom Geom.Tape Mixed.PacketSpec Incidence Beacon
open Avoider Recall Mix.Residues
open scoped Classical
noncomputable section
variable {A M V H Y Aux : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {U : Tables p} {n b d L : Nat} {D : Ports U n}
    {w v : Journal A M (Record D M V b Aux) g.d} {i j h r q z k : Nat}
    {a c : PortRef A M V D b Aux g.d}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {δ x y u v₀ x' y' : Int}
variable {t : Incidence.Program A M V D b Aux g.d} {l m : PortRef A M V D b Aux g.d}
variable {n₀ m₀ : Nat}
variable {source anchor length : Nat} {cut : Int} {vis : Int → Prop}
variable {miss : Nat → Prop}
variable {K : Geom.Control R} {P₀ : Pins K} {word : Word A}
  {data : Run A → Geom.Prior → Record D M V b Aux}
  {start left right finish θ : Nat}
  {W : Timeline T R s C L (Record D M V b Aux)}
variable {ok : Tape.WellFormed L t}
variable {t' : Incidence.Program A M V D b Aux g.d}
  {ok' : Tape.WellFormed L t'} {word' : Word A}
  {data' : Run A → Geom.Prior → Record D M V b Aux}
  {miss' : Nat → Prop} {source' anchor' left' right' : Nat}
  {a' c' m' : PortRef A M V D b Aux g.d}
  {u₀ : Panel K word T t} {u₁ : Panel K word' T t'}

open Dispatch
variable {a₀ : Orbit.Factors B} {C₀ : Dispatch.Clock D a₀}
  {d₀ j₀ : Int} {J : Instructions D M V} {Q : Fin n → Int → Prop}
  {O : Dispatch.Lists p} {I : Type} {P : Path (F.line t)} {W₀ : Intervals length}
  {post : Option Nat} {book : GSH.Control.Book I} {turn : Bool}
  {input output : V} {action : HAction p M V} {span : Nat → Prop}

variable {window origin leftAt rightAt : Nat}
  {slot : Fin n} {rawPad rawTail : Word A}
variable {H₀ L₀ : Trial.Cut A}


structure Spliced (F : Almanac T R s C L (Record D M V b Aux))
    (P₀ : Pins K) (word word' : Word A)
    (data' : Run A → Geom.Prior → Record D M V b Aux)
    (t t' : Incidence.Program A M V D b Aux g.d)
    (source leftAt rightAt θ : Nat) : Prop where
  west : Portage F P₀ word word' data' t t' source leftAt (K.coord word' rightAt)
  east : Trial.EastBand P₀ word' rightAt
  assessed : Assessed F P₀ word' data' t' source (leftAt-Trial.reach g)
    leftAt rightAt (rightAt+Trial.reach g) θ
  timely : (F.line t').next source<K.coord word' rightAt+seamCost s g C

namespace WinningFlight
variable (winner : WinningFlight F P₀ word data t ok source window origin anchor h turn J O
  C₀ Q j₀ slot leftAt)
include winner


theorem splice
    (hard : F.Final) (room : seamSpace s g C) (wf : WellFormed L t')
    (part : Fragment R word word' 0 leftAt) (values : WestData K word leftAt data data')
    (text : t'=K.project word' T data')
    (west : Trial.WestBand P₀ word' leftAt) (east : Trial.EastBand P₀ word' rightAt)
    (meet : HighMeeting K word' (leftAt-Trial.reach g)
      leftAt rightAt (rightAt+Trial.reach g)) :
    Spliced F P₀ word word' data' t t' source leftAt rightAt (bit s turn) := by
  have dep := meet.departure west.left.shape east.right text
  have e := winner.lane.portage winner.flight winner.assessed.high hard wf
    part values west.left text dep
  have high : HighOrigin P₀ word' data' (F.actual t' wf) (leftAt-Trial.reach g)
      leftAt rightAt (rightAt+Trial.reach g) source :=
    ⟨meet,west.left.shape,east.right,east.quiet,winner.assessed.high.room,
      winner.lane.small,winner.lane.size,text,e.site,e.live,by have := e.strict;omega,
      by have := e.far;omega,winner.lane.previous winner.flight part e.coord⟩
  exact ⟨e,east,⟨wf,high,winner.assessed.short,high.arrival hard room east winner.assessed.short,
    e.guard,e.far⟩,(high.timely hard room east).1⟩

def raw := Trial.high winner.lane.offer (winner.lane.placed winner.flight)

theorem reference
    (hard : F.Final) (room : seamSpace s g C) (wf : WellFormed L t')
    (part : Trial.East R winner.raw rawTail)
    (values : WestData K word leftAt data data')
    (text : t'=K.project (winner.raw.apply rawTail) T data') :
    Spliced F P₀ word (winner.raw.apply rawTail) data' t t' source leftAt leftAt (bit s turn) :=
  winner.splice hard room wf
    (part.before.smaller (Nat.le_refl _) (Nat.le_trans (Nat.le_add_right ..) winner.arms.ahead))
    values text (winner.arms.west rawTail) (winner.arms.east part) (winner.arms.self part)

theorem inserted
    (hard : F.Final) (room : seamSpace s g C) (wf : WellFormed L t')
    (values : WestData K word leftAt data data')
    (text : t'=K.project (winner.raw.join rawPad rawTail) T data')
    (other : Trial.Band P₀ H₀) (part : Trial.East R H₀ rawTail) (pads : Iter R.pad rawPad) :
    Spliced F P₀ word (winner.raw.join rawPad rawTail) data' t t'
      source leftAt (winner.raw.resume rawPad) (bit s turn) := by
  have west := winner.arms.sent rawPad rawTail
  have east := other.received part (winner.raw.given rawPad rawTail H₀ P₀.covariant)
  exact winner.splice hard room wf (winner.raw.western R rawPad rawTail) values text west east
    (Trial.meet west east (winner.raw.sequence _) (winner.raw.pads _ _ pads))

end WinningFlight
end
end GSH.Bidding
