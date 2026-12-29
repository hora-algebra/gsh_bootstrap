module

public import GSH.Mixed.Geom.FixedScreen

@[expose] public section

/-! One physical realization of a preselected list pair.
The raw words and projections on which the individual
realizations are witnessed need not be syntactically equal. -/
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


structure Aperture (F : Almanac T R s C L (Record D M V b Aux))
    (t : Incidence.Program A M V D b Aux g.d) (miss : Nat → Prop)
    (source anchor θ : Nat) (c : Int) where
  control : Geom.Control R
  pins : Pins control
  raw : Word A
  labels : Run A → Geom.Prior → Record D M V b Aux
  first : Nat
  west : Nat
  east : Nat
  last : Nat
  physical : Assessed F pins raw labels t source first west east last θ
  value : (control.coord raw east:Int)=c
  mask : hidden pins raw labels T t west east=miss
  place : arrivalAt F control raw t east θ=anchor

namespace Aperture

def placed
    (high : HighOrigin P₀ word data (F.actual t ok) start left right finish source)
    (guard : start+2*g.base*g.d≤left)
    (far : source+seamMargin K≤K.coord word right)
    (ready : Places (F.actual t ok) source k span turn anchor)
    (whereAt : (K.coord word right:Int)=cut) (mem : span (K.coord word right))
    (mask : hidden P₀ word data T t left right=miss) :
    Aperture F t miss source anchor (bit s turn) cut :=
  ⟨K,P₀,word,data,start,left,right,finish,
    ⟨ok,high,allowed _ _,ready.ready mem,guard,far⟩,whereAt,mask,ready.offer _ mem⟩

variable (e : Aperture F t miss source anchor θ cut)

def complete (Z : D.E.Coarse B.k) (h : Nat) :=
  paidOff F (B:=B) Z e.pins e.raw e.labels t source e.west e.east θ h

def comparison (h : Nat) :=
  (panelScreen F e.pins e.raw e.labels t source e.west e.east θ h).Central
    (hidden e.pins e.raw e.labels T t e.west e.east)

include e

theorem axis : Axis F t miss source anchor := by
  have a := e.physical.axis
  rwa [e.mask,e.place] at a

theorem settled (h : Nat)
    (clear : (screen F t miss source anchor h).Clear (B:=B) (s:=s) (R:=R)
      Z (viewAt F t h anchor) source anchor cut) :
    e.complete (B:=B) Z h := by
  unfold complete paidOff panelScreen
  rw [e.value,e.place,e.mask]
  exact clear

theorem fields (fin : F.Final) (yes : e.complete (B:=B) Z h)
    (twin : TwinSuffix T e.control e.raw word' e.east right' e.labels data' t t') :
    sender F (B:=B) Z (e.control.westTape (e.raw.take e.west) e.west T e.labels) source h ∧
      receiver F B e.control word' data' t' right' θ h ∧
      e.comparison h :=
  (e.physical.split fin twin).mp yes

end Aperture

def queried (O : Dispatch.Lists p) (F : Almanac T R s C L (Record D M V b Aux))
    (t : Incidence.Program A M V D b Aux g.d) (miss : Nat → Prop)
    (source anchor h : Nat) : Dispatch.Lists p :=
  {O with back := (screen F t miss source anchor h).backs,
          ahead := (screen F t miss source anchor h).fronts}

end
end GSH.Bidding
