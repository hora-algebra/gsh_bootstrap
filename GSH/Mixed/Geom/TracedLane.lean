module

public import GSH.Mixed.Geom.NearLane

@[expose] public section

/-! Extra and shifted families have fixed visibility over
an entire spare request. Only the numerical conditions on the
chosen slot need to be verified against its exact age. -/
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

variable (lane : InLane (F.actual t ok) K word data window origin source)
    (trace₀ : LaneTrace R word origin source width target pitch f run)
    (early : (source:Int)+seamMargin K≤cut)
    (last : cut+2*(g.d:Int)≤target)
    (inside : span cut.toNat)
    (good : P₀.lamp.Q<pitch → P₀.lamp.allowed pitch f cut κ)
    (safe : DirectedQuiet K pitch (High.shift f target) target cut)
include lane trace₀ early last inside good safe

theorem present_extra
    (near : cut≤source+100*(s.R:Int))
    (start : (run.lo:Int)+source≤cut+origin) :
    presentAt F P₀ word data t source origin
      (unresolved K word data T t (fun v => v.hi<origin) (fun v => origin<v.lo ∧ v≠run))
      span cut := by
  let c := origin+(cut.toNat-source)
  have loc : cut+origin=(source:Int)+c := by unfold c;omega
  have hi := trace₀.front loc last
  have quiet := trace₀.quiet P₀.covariant (by omega) hi loc safe
  obtain ⟨v,sweep,_,_⟩ := lane.sweep (x:=100*s.R) (Nat.le_refl _)
  exact projected lane (lane.extra (by omega) (by omega)
    trace₀.run (by omega) hi (trace₀.legal loc _ good) quiet) loc inside
    (fun _ high => fixed_extra high sweep (by omega) (by omega) trace₀.run (by omega) hi)

theorem present_shifted
    (probe : width≤100*s.R)
    (near : cut≤source+((g.base*pitch:Nat):Int))
    (past : (source:Int)+width+2*K.pre+2*g.d≤cut) :
    presentAt F P₀ word data t source origin
      (unresolved K word data T t (fun v => v.Before run) (fun v => run.Before v))
      span cut := by
  let c := origin+(cut.toNat-source)
  have loc : cut+origin=(source:Int)+c := by unfold c;omega
  have hi := trace₀.front loc last
  have lo := trace₀.far (K:=K) loc (by omega)
  have quiet := trace₀.quiet P₀.covariant (by omega) hi loc safe
  have := trace₀.near
  exact projected lane (lane.shifted (by omega) (by rw [trace₀.period];omega)
    trace₀.run (by omega) lo hi (trace₀.legal loc _ good) quiet) loc inside
    (fun _ high => fixed_stretch high ⟨trace₀.run,by omega,hi⟩)

end
end GSH.Bidding
