module

public import GSH.Mixed.Geom.ArmReadings

@[expose] public section

/-! The actual exclusion theorem on a physical high pair.
Each side tests its own reference spelling. The only
remaining simultaneous check has a genuine crossing output. -/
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


def panelScreen (F : Almanac T R s C L (Record D M V b Aux))
    (P₀ : Pins K) (word : Word A) (data : Run A → Geom.Prior → Record D M V b Aux)
    (t : Incidence.Program A M V D b Aux g.d)
    (source left right θ h : Nat) :=
  screen F t (hidden P₀ word data T t left right) source
    (arrivalAt F K word t right θ) h

def paidOff (F : Almanac T R s C L (Record D M V b Aux))
    (Z : D.E.Coarse B.k) (P₀ : Pins K) (word : Word A)
    (data : Run A → Geom.Prior → Record D M V b Aux)
    (t : Incidence.Program A M V D b Aux g.d)
    (source left right θ h : Nat) :=
  let c := arrivalAt F K word t right θ
  (panelScreen F P₀ word data t source left right θ h).Clear
    (B:=B) (R:=R) (s:=s) Z (viewAt F t h c) source c (K.coord word right)

structure Assessed (F : Almanac T R s C L (Record D M V b Aux))
    (P₀ : Pins K) (word : Word A) (data : Run A → Geom.Prior → Record D M V b Aux)
    (t : Incidence.Program A M V D b Aux g.d)
    (source start left right finish θ : Nat) : Prop where
  valid : WellFormed L t
  high : HighOrigin P₀ word data (F.actual t valid) start left right finish source
  short : θ≤s.g
  site : (F.actual t valid).Arrival source (K.coord word right) θ ((F.line t).next source)
  guard : start+2*g.base*g.d≤left
  far : source+seamMargin K≤K.coord word right

namespace Assessed
variable (yes : Assessed F P₀ word data t source start left right finish θ)
include yes

theorem axis : Axis F t (hidden P₀ word data T t left right) source
    (arrivalAt F K word t right θ) :=
  actual_axis yes.valid yes.high yes.short yes.site

theorem genuine
    (slot : RawSlot L t a c) (past : a.output<source) (later : source<c.output) :
    hidden P₀ word data T t left right c.output :=
  Bridge.interleaved yes.high slot past later

theorem center (h : Nat) :
    ¬(panelScreen F P₀ word data t source left right θ h).middle ↔
      (panelScreen F P₀ word data t source left right θ h).Central
        (hidden P₀ word data T t left right) := by
  constructor
  · intro no a c ask which check
    apply no
    refine ⟨a,c,ask,?_,check⟩
    rcases which with e|e
    · have h' := (yes.axis.center _ ask.1.ends.1 e).1
      exact ⟨fun k => Nat.lt_asymm h' k.1.1,fun k => k.1.2.1 e⟩
    have h' := (yes.axis.center _ ask.1.ends.2.1 e).1
    exact ⟨fun k => Nat.lt_asymm h' k.2.1,fun k => k.2.2.1 e⟩
  intro no pass
  obtain ⟨a,c,test,cross,checks⟩ := Bridge.bilateral yes.high pass
  exact no a c test cross checks

theorem split (fin : F.Final)
    (pair : TwinSuffix T K word word' right right' data data' t t') :
    paidOff F (B:=B) Z P₀ word data t source left right θ h ↔
      sender F (B:=B) Z (K.westTape (word.take left) left T data) source h ∧
      receiver F B K word' data' t' right' θ h ∧
      (panelScreen F P₀ word data t source left right θ h).Central
        (hidden P₀ word data T t left right) := by
  rw [←sender_actual fin yes.high yes.guard yes.far yes.axis,
    ←(EastReading.of_twin fin yes.high.fit pair).fields,
    ←receiver_actual yes.high,←yes.center]
  constructor
  · intro clear
    exact ⟨clear.sender,clear.receiver,clear.middle⟩
  rintro ⟨a,b,c⟩
  exact ⟨a.west,b.east,c,a.early,b.late⟩

omit yes in
theorem rejected
    (yes : Assessed F P₀ word data (Journal.erase w) source start left right finish θ)
    (mem : Unpaid F w r source (horizon h)) (visit : Attend (F.changed w) source)
    (check : paidOff F (B:=B) Z P₀ word data (Journal.erase w) source left right θ h)
    (space : 10*B.k<s.δ) : Bidding.rejected F (B:=B) Z w h source :=
  excluded mem visit yes.high yes.short yes.site rfl check space

end Assessed
end
end GSH.Bidding
