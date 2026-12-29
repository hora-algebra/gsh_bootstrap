module

public import GSH.Mixed.Geom.Remembered

@[expose] public section

/-! Every continued high receipt supplies the unshifted
splicing data and a literal comparison back to its original. -/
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

variable {E : Type} {service : Dispatch.Service T p}
    {config : Pinning.Config E service.n service.τ} {S : Dispatch.Station service config}
    {center : Nat}

namespace WinningFlight
variable (winner : WinningFlight F P₀ word data t ok source window origin anchor h turn J O
  C₀ Q j₀ slot leftAt)
include winner


theorem preserved
    (hard : F.Final) (room : seamSpace s g C) (wf : WellFormed L t')
    (part : Trial.East R winner.raw rawTail)
    (values : SameValues K word data data' 0 winner.raw.front)
    (text : t'=K.project (winner.raw.apply rawTail) T data') :
    Spliced F P₀ word (winner.raw.apply rawTail) data' t t' source leftAt leftAt (bit s turn) ∧
    Remembered F t t' source (K.coord word leftAt) (bit s turn) := by
  have ahead : leftAt+g.G≤winner.raw.front := winner.arms.ahead
  have bare : Bare R word leftAt (leftAt+g.G) (4000*g.base) := winner.arms.past
  have view : Fragment R word (winner.raw.apply rawTail) 0 (leftAt+g.G) :=
    part.before.smaller (Nat.le_refl _) ahead
  have west : WestData K word leftAt data data' := by
    have := winner.lane.size_bound
    exact values.west (by omega)
  have past : SamePast t t' (K.coord word leftAt+Trial.reach g) :=
    winner.lane.long_guard winner.flight bare view (values.narrow ahead) text
  have east : Trial.EastBand P₀ word leftAt := winner.arms.in_place.2.1
  have timely := winner.assessed.high.timely hard room east
  have time : (F.line t).next source≤K.coord word leftAt+Trial.reach g := by
    unfold seamSpace at room
    omega
  have now := (F.line t).next_site timely.2
  have other := hard.smooth ok wf ((past.shorter time).smooth R.letter) ⟨timely.2,now⟩
  exact ⟨winner.reference hard room wf part west text,ok,wf,⟨winner.lane.live,winner.lane.site⟩,
    winner.assessed.site,past,time,other.other⟩

end WinningFlight
end
end GSH.Bidding

