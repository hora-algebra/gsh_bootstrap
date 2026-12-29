module

public import GSH.Mixed.Geom.LaneAngles

@[expose] public section

/-! Filling the placement predicate for an actual spare. The
ordinary case uses the projected negative prefix test. -/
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

variable {window origin rawAt width target pitch len : Nat}
  {f : High.Line A} {run : Run A} {κ : Int}

theorem projected
    (lane : InLane (F.actual t ok) K word data window origin source)
    (flight : Flight P₀ word s origin rawAt)
    (same : cut+origin=(source:Int)+rawAt) (inside : span cut.toNat)
    (fixed : ∀ e : WellFormed L t, HighOrigin P₀ word data (F.actual t e)
      (rawAt-Trial.reach g) rawAt rawAt (rawAt+Trial.reach g) source →
      hidden P₀ word data T t rawAt rawAt=miss) :
    presentAt F P₀ word data t source origin miss span cut := by
  have := lane.position flight
  exact ⟨rawAt,flight,same,by rwa [show K.coord word rawAt=cut.toNat by omega],fixed⟩

theorem present_ordinary
    (lane : InLane (F.actual t ok) K word data window origin source)
    (near : (source:Int)+seamMargin K≤cut) (short : cut≤source+100*(s.R:Int))
    (inside : span cut.toNat) (no : NoPrefix K (letters t) cut.toNat) :
    presentAt F P₀ word data t source origin (fun _ => False) span cut := by
  let c := origin+(cut.toNat-source)
  have loc : cut+origin=(source:Int)+c := by unfold c;omega
  have := lane.size_bound
  have e := (lane.raw_at (x:=c) (by omega) (by omega)).1
  rw [←show K.coord word c=cut.toNat by omega] at no
  have neg := lane.no_prefix (by omega) (by omega) no
  exact projected lane (lane.short (by omega) (by omega) no) loc inside
    (fun _ _ => fixed_ordinary neg)

end
end GSH.Bidding
