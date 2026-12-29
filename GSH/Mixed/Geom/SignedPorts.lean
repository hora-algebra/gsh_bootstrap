module

public import GSH.Mixed.Geom.SignedEntries

@[expose] public section

/-! Translation of the records seen at two completed cuts.
The input trim of the first visible support need not agree. -/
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
variable {P Q : Line} {n₀ m₀ : Nat}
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


structure Moved (x : Int) (a a' : PortRef A M V D b Aux d) : Prop where
  kind : a'.kind=a.kind
  saved : a'.saved=a.saved
  output : (a'.output:Int)=a.output+x
  left : a'.left=a.left+x
  right : a'.right=a.right+x

namespace Moved
variable (e : Moved x a a') (f : Moved x c c')
include e

theorem symm : Moved (-x) a' a := by
  have := e.left
  have := e.right
  have := e.output
  exact ⟨e.kind.symm,e.saved.symm,by omega,by omega,by omega⟩

theorem back : a'.back=a.back.shift x := by
  unfold PortRef.back
  rw [e.kind,e.saved,e.right]
  by_cases y : a.kind.right=true
  · simp [Record.back,y,Back.shift]
  simp [Record.back,y,Back.shift,Record.atU]
  omega

theorem ahead : a'.ahead=a.ahead.shift x := by
  unfold PortRef.ahead
  rw [e.kind,e.saved,e.left]
  by_cases y : a.kind.left=true
  · simp [Record.ahead,y,Ahead.shift]
  simp [Record.ahead,y,Ahead.shift,Record.atV]
  omega

include f

theorem compare : (a.output<c.output ↔ a'.output<c'.output) ∧
    (a.output=c.output ↔ a'.output=c'.output) := by
  have := e.output
  have := f.output
  omega

theorem item : a'.item c'=(a.item c).shift x := by
  unfold PortRef.item
  rw [e.kind,e.saved,f.saved,e.left,e.right,f.right]
  by_cases j : a.output=c.output
  · rw [ite_eq_left ((e.compare f).2.mp j),ite_eq_left j]
    have shift₁ (l z : Int) :
        a.saved.singleU (l+x) (z+x)=(a.saved.singleU l z).shift x := by
      simp [Record.singleU,Record.atU,Ports.Item.shift,Target.shift]
      omega
    have shift₂ (l z : Int) :
        a.saved.singleV (l+x) (z+x)=(a.saved.singleV l z).shift x := by
      simp [Record.singleV,Record.atV,Ports.Item.shift,Target.shift]
      omega
    unfold Record.localItem
    split
    · split
      · rfl
      exact shift₁ ..
    exact shift₂ ..
  rw [ite_eq_right (mt (e.compare f).2.mpr j),ite_eq_right j]
  rfl

end Moved
end
end GSH.Bidding
