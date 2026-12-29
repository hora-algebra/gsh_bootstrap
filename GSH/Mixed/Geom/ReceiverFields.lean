module

public import GSH.Mixed.Geom.PartialScreen

@[expose] public section

/-! Each right-field test can be run in coordinates from the
reference half of the contact. Its actual use needs no label
for the opposite endpoint. -/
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


def arrivalAt (F : Almanac T R s C L (Record D M V b Aux))
    (K : Geom.Control R) (word : Word A)
    (t : Incidence.Program A M V D b Aux g.d) (right θ : Nat) :=
  (F.line t).pick (GSH.Sites.front s (K.coord word right) θ)

def receiver (F : Almanac T R s C L (Record D M V b Aux)) (B : GSH.Orbit.Lamp A)
    (K : Geom.Control R) (word : Word A)
    (data : Run A → Geom.Prior → Record D M V b Aux)
    (t : Incidence.Program A M V D b Aux g.d) (right θ h : Nat) :=
  let c := arrivalAt F K word t right θ
  (consult F K word data t right θ h).RightFields (R:=R)
    B (viewAt F t h c) c (K.coord word right)

namespace EastReading
variable (e : EastReading F K word word' data data' t t' right right')
include e

theorem transfer (yes : receiver F B K word data t right θ h) :
    receiver F B K word' data' t' right' θ h := by
  let q := (K.coord word' right':Int)-K.coord word right
  have sum : (K.coord word' right':Int)=(K.coord word right:Int)+q := by unfold q;omega
  obtain ⟨⟨j,Y,x,y⟩,late⟩ := yes
  constructor
  · refine ⟨j,Y,?_,?_⟩
    · have anchor : (arrivalAt F K word' t' right' θ:Int)=
          arrivalAt F K word t right θ+q := e.offers θ
      rw [anchor,sum,U.east_shift _ q (e.fronts θ h)]
      rwa [show (arrivalAt F K word t right θ:Int)+q-(K.coord word right+q)=
        arrivalAt F K word t right θ-K.coord word right by omega]
    obtain ⟨z,nx,hit⟩ := y
    have next := e.pair.next (Int.le_refl _) nx
    rw [sum]
    refine ⟨z+q,next,?_⟩
    rwa [show z+q-(K.coord word right+q)=z-K.coord word right by omega]
  intro i bad
  have m := e.symm.events θ h i
  have f : D.atEast (K.coord word' right'+((K.coord word right:Int)-K.coord word' right'))
      (viewAt F t h (arrivalAt F K word t right θ))
      (i.shift ((K.coord word right:Int)-K.coord word' right'))
      ((consult F K word data t right θ h).onEast
        (i.shift ((K.coord word right:Int)-K.coord word' right'))) :=
    (D.atEast_shift (e.symm.views h θ) _ m).mpr bad
  rw [show K.coord word' right'+((K.coord word right:Int)-K.coord word' right')=
    (K.coord word right:Int) by omega] at f
  exact late _ f

theorem fields :
    receiver F B K word data t right θ h ↔ receiver F B K word' data' t' right' θ h :=
  ⟨e.transfer,e.symm.transfer⟩

end EastReading

theorem receiver_actual
    (high : HighOrigin P₀ word data (F.actual t ok) start left right finish source) :
    (screen F t (hidden P₀ word data T t left right) source
      (arrivalAt F K word t right θ) h).RightFields (R:=R) B
      (viewAt F t h (arrivalAt F K word t right θ))
      (arrivalAt F K word t right θ) (K.coord word right) ↔
      receiver F B K word data t right θ h := by
  constructor
  · rintro ⟨a,p₀⟩
    rw [Bridge.front_actual high] at a
    rw [Bridge.east_actual high] at p₀
    exact ⟨a,p₀⟩
  rintro ⟨a,p₀⟩
  constructor
  · rw [Bridge.front_actual high]
    exact a
  rw [Bridge.east_actual high]
  exact p₀

end
end GSH.Bidding
