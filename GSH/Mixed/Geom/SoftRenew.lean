module

public import GSH.Mixed.Geom.SoftRecipient

@[expose] public section

/-! The recipient calculation applies to every true high donor
on an arbitrary continuation licensed at that donor's right edge. -/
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


open GSH.Settling
variable {ahead : Out p M V} {slack cost : Nat}


namespace WinningFlight
variable (winner : WinningFlight F P₀ word data t ok source window origin anchor h turn J O
  C₀ Q j₀ slot leftAt)
include winner


variable (mem : Remembered F t t' source (K.coord word leftAt) (bit s turn))
    (fin : F.Final) (room : inwardSpace s g C (cost+100))
    (recipient : Recipient F t (K.coord word leftAt) q ahead post slack)
    (angle : ahead.2=turn)
include mem fin room recipient angle

theorem receive (enough : 300≤cost)
    (within : (F.line t).clock s.δ q≤
      (F.line t).clock s.δ ((F.line t).next source)+cost*s.δ) :
    Recipient F t' (K.coord word leftAt) q ahead post slack := by
  apply recipient.renew mem.old mem.new _ (winner.next mem fin room) enough within
  unfold gate
  rw [angle]
  exact mem.visit.visible.after

theorem receive_all (enough : 3000*p.L.H+2000≤cost) :
    Recipient F t' (K.coord word leftAt) q ahead post slack := by
  apply recipient.renew_all mem.old mem.new _ (winner.next mem fin room) enough
  unfold gate
  rw [angle]
  exact mem.visit.visible.after

theorem receive_spliced
    (splice : Spliced F P₀ word word' data' t t' source leftAt rightAt (bit s turn))
    (enough : 3000*p.L.H+2000≤cost) :
    Recipient F t' (K.coord word' rightAt) q ahead post slack := by
  rw [←splice.west.coord]
  exact winner.receive_all mem fin room recipient angle enough

end WinningFlight

end
end GSH.Bidding
