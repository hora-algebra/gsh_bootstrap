module

public import GSH.Mixed.Geom.RenewAxis

@[expose] public section

/-! Full renewal of the original winning tests on the donor
continuation. The center need not be absent, and no particular
shape of the noncrossing panels is assumed. -/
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

variable {center bound cost : Nat}


open GSH.Mix.Microscopic

namespace WinningFlight
variable (winner : WinningFlight F P₀ word data t ok source window origin anchor h turn J O
  C₀ Q j₀ slot leftAt)
include winner


structure Refreshed
    (winner : WinningFlight F P₀ word data t ok source window origin anchor h turn J O
      C₀ Q j₀ slot leftAt)
    (word' : Word A)
    (data' : Run A → Geom.Prior → Record D M V b Aux)
    (t' : Incidence.Program A M V D b Aux g.d) (rightAt : Nat) : Prop where
  place : K.coord word leftAt=K.coord word' rightAt
  offer : arrivalAt F K word' t' rightAt (bit s turn)=anchor
  clear : paidOff F (B:=B) C₀.coarse P₀ word' data' t' source leftAt rightAt (bit s turn) h
  taken : Q slot (K.coord word' rightAt)
  tests : B.tests g.d j₀ (script F t') (K.coord word' rightAt)
  order : J.shows O source anchor slot (Compass.ray B R.letter t') (K.coord word' rightAt)
  fixed : ∀ u, Next (Compass.ray B R.letter t') (K.coord word' rightAt) u →
    (s.δ:Int)≤5*(u-K.coord word' rightAt) →
    C₀.fixed (J.requests slot) (K.coord word' rightAt) u
  queries : ∀ base : Dispatch.Lists p,
    queried base F t (hidden P₀ word data T t leftAt leftAt) source anchor h=
      queried base F t' (hidden P₀ word' data' T t' leftAt rightAt) source anchor h
  pilot : SamePilot B R.letter t t' (K.coord word leftAt)

theorem refresh (mem : Remembered F t t' source (K.coord word leftAt) (bit s turn))
    (splice : Spliced F P₀ word word' data' t t' source leftAt rightAt (bit s turn))
    (lamp : P₀.lamp=B) (fin : F.Final) (room : inwardSpace s g C cost)
    (enough : spread h+500≤cost) :
    winner.Refreshed word' data' t' rightAt := by
  have loc := splice.west.coord
  have ap := winner.arrival mem splice
  obtain ⟨q,hq⟩ := winner.rescreen mem splice fin room enough
  have pil := winner.samePilot mem lamp
  refine ⟨loc,ap,?_,?_,?_,?_,?_,?_,pil⟩
  · have old := winner.clear
    unfold paidOff panelScreen at *
    rw [winner.offer] at old
    rw [ap,←loc]
    exact hq.clear pil old
  · rw [←loc]
    exact winner.taken
  · rw [←loc]
    exact winner.checked mem lamp
  · rw [←loc]
    exact pil.shows winner.order
  · rw [←loc]
    exact fun u v => winner.fixed u ((pil.east u).mpr v)
  intro base
  unfold queried
  rw [hq.backs,hq.fronts]

end WinningFlight
end
end GSH.Bidding
