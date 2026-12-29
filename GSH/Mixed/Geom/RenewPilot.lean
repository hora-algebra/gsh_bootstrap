module

public import GSH.Mixed.Geom.RescreenClear

@[expose] public section

/-! The actual first microscopic marker lies inside the literal
guard, whose prefix suffices also for all past marker tests. -/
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



theorem Remembered.equal_line (mem : Remembered F t t' source center θ)
    (i : Int) (hi : i<(center:Int)+Trial.reach g) : script F t i=script F t' i := by
  have big := mem.passed
  have late := mem.time
  have facts := F.space.facts
  have past := mem.past
  obtain ⟨a,b,c,one,two,le⟩ := past
  unfold script
  rw [one,two,letters_append,letters_append]
  simp only [High.line,List.getElem?_append_left (show i.toNat<(letters a).length by omega)]

open GSH.Mix.Microscopic


namespace WinningFlight
variable (winner : WinningFlight F P₀ word data t ok source window origin anchor h turn J O
  C₀ Q j₀ slot leftAt)
include winner

variable (mem : Remembered F t t' source (K.coord word leftAt) (bit s turn))
    (lamp : P₀.lamp=B)
include mem lamp

theorem samePilot : SamePilot B R.letter t t' (K.coord word leftAt) := by
  have high := winner.assessed.high
  have east : Trial.EastBand P₀ word leftAt := winner.arms.in_place.2.1
  have lit := high.high.sunlit high.before high.after high.text
  have size : B.Q≤(g.d:Int) := by
    rw [←lamp,←P₀.period]
    have := K.small
    omega
  obtain ⟨u,nx,lo⟩ := lit.marker east.cover high.text size
  have eq := lit.1.fix (leftAt+Trial.reach g) (by omega) (Nat.le_refl _)
  have hit : Next (Compass.ray B R.letter t') (K.coord word leftAt) u :=
    Compass.send B R.letter mem.past nx (Int.natCast_nonneg _) (by omega)
  refine ⟨ray_of_words B (fun i lt => mem.equal_line i (by omega)),?_⟩
  intro v
  constructor
  · intro n
    rwa [GSH.Mix.Aligned.next_unique n nx]
  intro m
  rw [GSH.Mix.Aligned.next_unique m hit]
  exact nx

theorem checked : B.tests g.d j₀ (script F t') (K.coord word leftAt) := by
  have q := Trial.room K
  have L : Review R (letters t) (letters t') (K.coord word leftAt)
      (K.coord word leftAt) (Trial.reach g) := by
    refine ⟨mem.past.lengths.1,mem.past.lengths.2,?_⟩
    intro i j lo hi eq
    rw [show j=i by omega]
    exact mem.equal_line i hi
  refine ⟨?_,?_,?_⟩
  · intro z seen before
    apply winner.tests.1 z _ before
    exact B.past _ _ _ (fun i _ hi =>
      mem.equal_line i (by obtain ⟨_,_⟩ := before; have := B.bp;omega)) seen
  · intro v nx quick
    exact winner.tests.2.1 _ (((winner.samePilot mem lamp).east _).mpr nx) quick
  rw [←lamp]
  apply L.virtual (P:=P₀) (by omega)
  rw [lamp]
  exact winner.tests.2.2

end WinningFlight
end
end GSH.Bidding
