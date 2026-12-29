module

public import GSH.Mixed.Geom.EastUpper
public import GSH.Mixed.Geom.BroadFlight

@[expose] public section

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




open Mixed.Cold.PortPack

structure EastDonor (F : Almanac T R s C L (Record D M V b Aux))
    (t t' : Incidence.Program A M V D b Aux g.d) (i j k : Nat) (turn : Bool) : Prop where
  old : WellFormed L t
  donor : Inward F t t' i (scope k)
  entry : i≤j
  fee : (F.line t).clock s.δ j≤(F.line t).clock s.δ i+245*s.δ
  edge : EastRoom F t' j turn
  power : PowerBound R t' j (j+Trial.reach g)

namespace WinningFlight
variable (winner : WinningFlight F P₀ word data t ok source window origin anchor h turn J O
  C₀ Q j₀ slot leftAt)
include winner

theorem eastern
    (mem : Remembered F t t' source (K.coord word leftAt) (bit s turn))
    (fin : F.Final) (room : inwardSpace s g C (scope k))
    (same : center=K.coord word leftAt) :
    EastDonor F t t' source center k turn := by
  subst center
  refine ⟨ok,winner.through mem fin room,winner.assessed.high.endAt,?_,
    mem.east_room winner.soft_zone,(winner.broad_memory mem fin).front⟩
  have route := winner.assessed.site
  have late := Nat.le_trans route.above route.visible.after
  unfold GSH.Sites.front at late
  exact Nat.le_trans ((F.line t).ordered s.δ (by omega)) route.short

end WinningFlight
end
end GSH.Bidding
