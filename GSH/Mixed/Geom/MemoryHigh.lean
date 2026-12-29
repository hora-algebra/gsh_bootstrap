module

public import GSH.Mixed.Geom.MemorySpan

@[expose] public section

/-! The original winner and its reference continuation agree
through an arbitrary protected cost or guarded literal distance.
These distances may be specified before choosing the raw guard. -/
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

namespace Remembered
variable (mem : Remembered F t t' source center θ)
include mem

theorem grid_to (power : PowerBound R t center (center+Trial.reach g))
    (room : viewedSpace s g C bound) (lo : 0≤x) (hi : x≤(center:Int)+bound) :
    F.grid t x=F.grid t' x := by
  rw [←Int.toNat_of_nonneg lo]
  exact Protected.grid ⟨mem.past,power⟩ mem.old mem.new room (by omega)

theorem clear_to (room : viewedSpace s g C bound) (hi : i≤center+bound) :
    (observed T R t i).2=none ↔ (observed T R t' i).2=none := by
  unfold viewedSpace at room
  have := g.positive
  rw [mem.signal (by omega)]

theorem unmarked_to (room : viewedSpace s g C bound) (hi : j≤center+bound+1) :
    Unmarked (observed T R t) i j ↔ Unmarked (observed T R t') i j :=
  ⟨fun h x l r => (mem.clear_to room (by omega : x≤center+bound)).mp (h x l r),
    fun h x l r => (mem.clear_to room (by omega : x≤center+bound)).mpr (h x l r)⟩

end Remembered

namespace WinningFlight
variable (winner : WinningFlight F P₀ word data t ok source window origin anchor h turn J O
  C₀ Q j₀ slot leftAt)
include winner


theorem power : PowerBound R t (K.coord word leftAt)
    (K.coord word leftAt+Trial.reach g) := by
  have fixed := winner.assessed.high.high.straight
  have last := fixed.fix _ (Nat.le_add_right leftAt (Trial.reach g)) (Nat.le_refl _)
  have raw : Bare R word leftAt (leftAt+g.G) (4000*g.base) := winner.arms.past
  have yes := fixed.powerBound winner.lane.text
    (raw.inside (Nat.le_refl _) (by unfold Trial.reach;omega))
  rwa [show K.coord word (leftAt+Trial.reach g)=K.coord word leftAt+Trial.reach g by omega] at yes

variable (mem : Remembered F t t' source (K.coord word leftAt) (bit s turn))
include mem

theorem protect : Protected R t t' (K.coord word leftAt) (Trial.reach g) :=
  ⟨mem.past,winner.power⟩

theorem grid_to (room : viewedSpace s g C bound)
    (lo : 0≤x) (hi : x≤(K.coord word leftAt:Int)+bound) :
    F.grid t x=F.grid t' x :=
  mem.grid_to winner.power room lo hi

theorem through (fin : F.Final) (room : inwardSpace s g C cost) :
    Inward F t t' source cost :=
  (winner.protect mem).inward fin room mem.old mem.new winner.assessed.high.endAt

theorem next (fin : F.Final) (room : inwardSpace s g C (cost+100)) :
    Inward F t t' ((F.line t).next source) cost :=
  (winner.through mem fin room).next mem.old mem.site.1

end WinningFlight
end
end GSH.Bidding
