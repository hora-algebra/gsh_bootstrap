module

public import GSH.Mixed.Geom.RenewPilot

@[expose] public section

/-! The old and new offers have a common endpoint and therefore
a common charged screening prefix. -/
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



namespace WinningFlight
variable (winner : WinningFlight F P₀ word data t ok source window origin anchor h turn J O
  C₀ Q j₀ slot leftAt)
include winner

variable (mem : Remembered F t t' source (K.coord word leftAt) (bit s turn))
    (splice : Spliced F P₀ word word' data' t t' source leftAt rightAt (bit s turn))
include mem splice


theorem arrival : arrivalAt F K word' t' rightAt (bit s turn)=anchor := by
  have seen := mem.visit.same_past (B:=F.actual t' mem.new) (P:=F.P)
    (z:=F.o t) (z':=F.o t') mem.through mem.other rfl rfl
  rw [←winner.offer]
  unfold arrivalAt
  rw [←splice.west.coord]
  exact seen.2.2.symm

variable (fin : F.Final) (room : inwardSpace s g C cost)
    (enough : spread h+500≤cost)
include fin room enough

theorem rescreen : ∃ q,
    Rescreen F t t' (hidden P₀ word data T t leftAt leftAt)
      (hidden P₀ word' data' T t' leftAt rightAt) source anchor (K.coord word leftAt) h q := by
  obtain ⟨q,same,_,live,other,site,_,pay⟩ := winner.through mem fin room
  have past := same.smooth R.letter
  have first := winner.assessed.axis
  rw [winner.offer] at first
  have second := splice.assessed.axis
  rw [winner.arrival mem splice] at second
  have located := splice.assessed.located
  rw [←splice.west.coord] at located
  refine ⟨q,first,second,winner.assessed.located,located,past,?_,site,?_⟩
  · exact Timeline.Smooth.exposed (A:=F.actual _ mem.old) (B:=F.actual _ mem.new) (P:=F.P)
      (o:=F.o t) (o':=F.o t') past live other rfl rfl site
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ enough) _) pay

end WinningFlight
end
end GSH.Bidding
