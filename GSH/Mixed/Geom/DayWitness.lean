module

public import GSH.Mixed.Geom.DayLow

@[expose] public section

/-! Assemble the three spellings from an assessed receiver and
a winning donor with a common raw continuation. -/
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

variable {word₂ : Word A} {data₂ : Run A → Geom.Prior → Record D M V b Aux}
  {t₂ : Incidence.Program A M V D b Aux g.d} {q' : Nat}

theorem through_point
    (mem : Remembered F t t' source (K.coord word leftAt) (bit s turn))
    (fin : F.Final) (room : inwardSpace s g C (cost+100))
    (limit : (F.line t).clock s.δ q'≤(F.line t).clock s.δ source+cost*s.δ) :
    Follow.ThroughPoint F t t' q' := by
  refine Follow.ThroughPoint.of_inward mem.old mem.new (winner.through mem fin room) ?_
  rw [Nat.add_mul]
  omega

theorem day
    (mem : Remembered F t t' source (K.coord word leftAt) (bit s turn))
    (fin : F.Final) (last : Boundary.AtLast F) (laws : Laws T)
    (room : inwardSpace s g C (cost+100))
    (limit : (F.line t).clock s.δ q'≤(F.line t).clock s.δ source+cost*s.δ)
    (live : Assessed F P₀ word₂ data₂ t₂ source' start left right finish θ)
    (past : TwinSuffix T K word' word₂ rightAt right data' data₂ t' t₂)
    (same : K.coord word' rightAt=K.coord word leftAt)
    (pay : q'+K.coord word₂ right=q+K.coord word leftAt) :
    Follow.DayPair F t t' t₂ source' source (K.coord word₂ right)
      (K.coord word leftAt) q q' cost := by
  have size := live.high.fit
  have shift := Nat.le_trans live.site.above live.site.visible.after
  unfold GSH.Sites.front at shift
  change _≤(F.line t₂).next source' at shift
  refine ⟨winner.through_point mem fin room limit,?_,size,laws,⟨_,_,_,_,_,_,_,past,same,rfl⟩,
    winner.assessed.high.endAt,by omega,pay,limit⟩
  rw [←same]
  apply Boundary.from_twin last fin mem.new live.valid size _ past
  rw [same]
  have lo := mem.passed
  have hi := mem.other
  change _≤(F.line t').bound
  omega

end WinningFlight
end
end GSH.Bidding

