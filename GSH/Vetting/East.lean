module

public import GSH.Vetting.Page

@[expose] public section

set_option autoImplicit false
namespace GSH.Vetting
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall Incidence Beacon
open scoped Classical
noncomputable section

variable {A M V Aux E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j k a r q m h n b origin costs anchor : Nat}
    {U : Tables p} {D : Ports U n}
    {t u : Incidence.Program A M V D b Aux g.d}
    {l z w y e v l' z' e' w' : PortRef A M V D b Aux g.d}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {S : Bidding.Screen t L} {miss : Nat → Prop} {δ x x' : Int}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
open Bidding
open Mix.Residues

variable {W : Control R} {pin : Pins W}
    {word word' : Word A} {o o' : Run A → Geom.Prior → Record D M V b Aux}
    {θ a' b₀ b' i' j' start finish start' finish' : Nat}
    {P₀ : Panel W word T t} {P₁ : Panel W word' T u} {pt : WellFormed L t} {pu : WellFormed L u}

variable (old : HighOrigin pin word o (F.actual t pt) start a b₀ finish i)
    (new : HighOrigin pin word' o' (F.actual u pu) start' a' b' finish' j)
    (read : EastReading F W word word' o o' t u b₀ b')
    (left : P₀.Actual o) (hit : Crossing pin P₀ a b₀)
    (right : P₁.Actual o') (pass : Crossing pin P₁ a' b')
    (pair : RoleMiddle L t u (W.coord word b₀) (W.coord word' b') i j P₀.ref P₁.ref)

include old new read in
theorem predictions :
    AheadCover (panelScreen F pin word o t i a b₀ θ costs)
      (panelScreen F pin word' o' u j a' b' θ costs)
      ((W.coord word' b':Int)-W.coord word b₀) := by
  unfold AheadCover panelScreen
  rw [Bridge.front_actual old,Bridge.front_actual new]
  intro m ok
  have k := read.front (θ:=θ) (h:=costs) (f:=m) ok
  refine ⟨_,k,?_⟩
  cases m with
  | single x => exact .single (EqAt.move ..)
  | left x a => exact .left (EqAt.move ..) _

include old left hit in
theorem future (mate : P₀.ref.Mate z L t) :
    strict W word o T t b₀ z.output := by
  apply (Bridge.strict_iff old mate.2.1).mpr
  have lt := mate.order F.length_pos
  refine ⟨Nat.lt_trans (old.first_role left hit).later lt,?_⟩
  rintro ⟨P,act,h,eq⟩
  rw [hit.unique h left act] at lt
  omega

include old new read left hit right pass in
theorem selection (one : P₀.ref.Mate z L t) (two : P₁.ref.Mate z' L u)
    (move : z.Shift z' (W.coord word b₀) (W.coord word' b')) :
    aim F t (hidden pin word o T t a b₀) i (arrivalAt F W word t b₀ θ) costs z.output ↔
    aim F u (hidden pin word' o' T u a' b') j (arrivalAt F W word' u b' θ) costs z'.output := by
  have h := future old left hit one
  have h' := future new right pass two
  rw [Bridge.east_select old one.2.1 h,Bridge.east_select new two.2.1 h']
  exact read.within_iff h h' move.moved θ _


end
end GSH.Vetting
