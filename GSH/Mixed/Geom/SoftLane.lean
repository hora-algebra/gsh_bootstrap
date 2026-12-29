module

public import GSH.Mixed.Geom.SoftZone
public import GSH.Mixed.Geom.MemoryHigh

@[expose] public section

/-! No hard output can occur strictly inside the right side
of a selected high flight's protected literal window. -/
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



namespace WinningFlight
variable (winner : WinningFlight F P₀ word data t ok source window origin anchor h turn J O
  C₀ Q j₀ slot leftAt)
include winner


theorem soft_zone : SoftZone L t (K.coord word leftAt)
    (K.coord word leftAt+Trial.reach g) := by
  intro a known after before
  obtain ⟨z,wit,_,rfl⟩ := Panel.at_ref winner.lane.text winner.lane.size F.length_pos known
  rw [z.ref_positions.2,←wit.coords.2.2] at after before
  rw [z.ref_kind,z.bits.1]
  have r := winner.lane.ruler
  have c := winner.lane.position winner.flight
  have m := (winner.lane.placed winner.flight).fits
  change window+8*g.G≤leftAt ∧ leftAt=leftAt ∧ leftAt≤window+12*g.G at m
  unfold Trial.reach at before
  apply winner.lane.corridor.soft z.ok.run
  · apply Nat.lt_of_not_ge
    intro bad
    have e : window+20*g.G≤z.date := by
      have := z.ok.run.offset
      have := z.ok.early
      have := z.enter
      unfold Panel.first at this
      unfold Panel.date
      omega
    have := (K.coord_mono word e).1
    omega
  · apply Nat.lt_of_not_ge
    intro bad
    have e : z.date≤window :=
      Nat.le_trans z.ok.early.2.2.2 (Nat.le_trans z.ok.inner.1 bad)
    have := (K.coord_mono word e).1
    omega

theorem soft_reference (mem : Remembered F t t' source (K.coord word leftAt) (bit s turn)) :
    SoftZone L t' (K.coord word leftAt) (K.coord word leftAt+Trial.reach g) :=
  winner.soft_zone.from_past mem.past

end WinningFlight

end
end GSH.Bidding
