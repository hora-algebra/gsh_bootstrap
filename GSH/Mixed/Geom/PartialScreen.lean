module

public import GSH.Mixed.Geom.WestRays

@[expose] public section

/-! Split the necessary rejection into a sender part, a
receiver part, and a genuine central declaration. -/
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


namespace Screen
variable {S : Screen t L}

structure LeftFields (S : Screen t L) (Z : D.E.Coarse B.k)
    (source : Nat) (cut : Int) : Prop where
  west : ∃ s₀ X, D.West source cut S.backs s₀ X
  early : ∀ i, ¬D.atWest cut s.δ (Compass.ray B R.letter t) Z i (S.onWest i)

structure RightFields (S : Screen t L) (B : GSH.Orbit.Lamp A)
    (vis : Int → Prop) (anchor : Nat) (cut : Int) : Prop where
  east : ∃ s₀ Y, D.East anchor cut S.fronts (Compass.ray B R.letter t) s₀ Y
  late : ∀ i, ¬D.atEast cut vis i (S.onEast i)

def Central (S : Screen t L) (miss : Nat → Prop) :=
  ∀ a c, S.ask a c → (miss a.output ∨ miss c.output) → ¬check t L S.sees a c

theorem Clear.sender (ok : S.Clear (B:=B) (R:=R) (s:=s) Z vis source anchor cut) :
    S.LeftFields (B:=B) (R:=R) (s:=s) Z source cut := ⟨ok.west,ok.early⟩

theorem Clear.receiver (ok : S.Clear (B:=B) (R:=R) (s:=s) Z vis source anchor cut) :
    S.RightFields (R:=R) B vis anchor cut := ⟨ok.east,ok.late⟩

theorem Clear.center
    (ok : (screen F t miss source anchor h).Clear (B:=B) (R:=R) (s:=s)
      Z vis source anchor cut)
    (ax : Axis F t miss source anchor) :
    (screen F t miss source anchor h).Central miss := by
  intro a c ask which chk
  apply ok.middle
  refine ⟨a,c,ask,?_,chk⟩
  rcases which with y|y
  · have hi := (ax.center a ask.1.ends.1 y).1
    exact ⟨fun z => Nat.lt_asymm hi z.1.1,fun z => z.1.2.1 y⟩
  have hi := (ax.center c ask.1.ends.2.1 y).1
  exact ⟨fun z => Nat.lt_asymm hi z.2.1,fun z => z.2.2.1 y⟩

end Screen

theorem WestReading.fields (seen : WestReading F t t' source)
    (axes : Axis F t miss source anchor)
    (agree : SameRay (Compass.ray B R.letter t) (Compass.ray B R.letter t') cut B.k) :
    (screen F t miss source anchor h).LeftFields (B:=B) (R:=R) (s:=s) Z source cut ↔
    (departing F t' source h).LeftFields (B:=B) (R:=R) (s:=s) Z source cut := by
  constructor
  · rintro ⟨a,b₀⟩
    rw [seen.backs] at a
    rw [seen.events axes] at b₀
    exact ⟨a,fun i m => b₀ _ ((SameRay.west agree i).mpr m)⟩
  rintro ⟨a,b₀⟩
  constructor
  · rw [seen.backs];exact a
  intro i m
  rw [seen.events axes] at m
  exact b₀ _ ((SameRay.west agree i).mp m)

end
end GSH.Bidding
