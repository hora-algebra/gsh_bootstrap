module

public import GSH.Mixed.Geom.SoftLane
public import GSH.Mixed.Geom.PastRank

@[expose] public section

/-! The arrival, finite ruler and first-hard guarantees of a
canonical high donor survive every legal continuation. -/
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


structure EastRoom (F : Almanac T R s C L (Record D M V b Aux))
    (t : Incidence.Program A M V D b Aux g.d) (j : Nat) (turn : Bool) : Prop where
  valid : WellFormed L t
  live : F.aim t j turn < (F.line t).bound
  close : F.aim t j turn ≤ j+Trial.reach g
  span : j+Trial.reach g ≤ headAt t
  soft : SoftZone L t j (j+Trial.reach g)

namespace Remembered
variable (mem : Remembered F t t' source j (bit s turn))
include mem

theorem first_site :
    (F.actual t' mem.new).Arrival source j (bit s turn) ((F.line t).next source) ∧
    F.aim t j turn=F.aim t' j turn := by
  have h := mem.visit.same_past (B:=F.actual t' mem.new)
    (P:=F.P) (z:=F.o t) (z':=F.o t') mem.through mem.other rfl rfl
  exact ⟨h.1,h.2.2⟩

theorem east_room (soft : SoftZone L t j (j+Trial.reach g)) :
    EastRoom F t' j turn :=
  ⟨mem.new,mem.first_site.1.live,Nat.le_trans mem.first_site.1.visible.after mem.time,
    mem.past.lengths.2,soft.from_past mem.past⟩

end Remembered


namespace WinningFlight
variable (winner : WinningFlight F P₀ word data t ok source window origin anchor h turn J O
  C₀ Q j₀ slot leftAt)
include winner


theorem east_room (mem : Remembered F t t' source (K.coord word leftAt) (bit s turn))
    (splice : Spliced F P₀ word word' data' t t' source leftAt rightAt (bit s turn)) :
    EastRoom F t' (K.coord word' rightAt) turn := by
  rw [←splice.west.coord]
  exact mem.east_room winner.soft_zone

end WinningFlight
end
end GSH.Bidding
