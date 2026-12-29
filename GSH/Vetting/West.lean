module

public import GSH.Vetting.East
public import GSH.Mixed.Geom.RoleSigns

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

theorem solo (move : MiddleShift e e' i j) :
    ItemAt U ((j:Int)-i) (e.item e).goal (e'.item e').goal := by
  simp only [PortRef.item,ite_true]
  rw [←move.kind,←show {e.saved with extra:=e'.saved.extra}=e'.saved from move.data]
  exact move.left.item move.right_eq e.saved _

theorem double (one : l.Mate z L t) (two : l'.Mate z' L u)
    (pos : 0<L)
    (left : EqAt U δ l.left l'.left)
    (right : EqAt U δ z.right z'.right)
    (w : l.saved.left.weak=l'.saved.left.weak)
    (e : z.saved.right=z'.saved.right) :
    ItemAt U δ (l.item z).goal (l'.item z').goal := by
  simp only [PortRef.item,ite_eq_right (Nat.ne_of_lt (one.order pos)),ite_eq_right (Nat.ne_of_lt (two.order pos)),Record.pair]
  rw [w,e]
  exact .pair left right _ _ _

variable {val : Page U b}
include left hit right pass pair in
theorem available_same (past : Stored F pin word o t i a b₀ costs val)
    (next : Stored F pin word' o' u j a' b' costs val) :
    available F t i costs P₀.ref=available F u j costs P₁.ref := by
  unfold available
  rw [←past.paired _ left hit,←next.paired _ right pass,pair.shift.spanX]

include left hit right pass pair in
theorem regain (past : Stored F pin word o t i a b₀ costs val)
    (next : Stored F pin word' o' u j a' b' costs val)
    (atSite : EqAt U ((W.coord word' b':Int)-W.coord word b₀) i j)
    (ax : Axis F u (hidden pin word' o' T u a' b') j (arrivalAt F W word' u b' θ))
    (two : l'.Mate P₁.ref L u)
    (aimed : aim F u (hidden pin word' o' T u a' b') j (arrivalAt F W word' u b' θ) costs l'.output) :
    ∃ l : PortRef A M V D b Aux g.d, l.Mate P₀.ref L t ∧
      aim F t (hidden pin word o T t a b₀) i (arrivalAt F W word t b₀ θ) costs l.output ∧
      ItemAt U ((W.coord word' b':Int)-W.coord word b₀)
        (l.item P₀.ref).goal (l'.item P₁.ref).goal := by
  have yes := acquired pair.new ax two aimed
  rw [←available_same left hit right pass pair past next] at yes
  have role : P₀.ref.kind.left=false ∧ P₀.ref.kind.right := by
    rw [pair.shift.kind]
    exact two.roles.2.2
  obtain ⟨l,one,seen,eq,me⟩ := recover (miss:=hidden pin word o T t a b₀)
    (anchor:=arrivalAt F W word t b₀ θ) pair.old role yes
  exact ⟨l,one,seen,double one two F.length_pos (transported atSite me)
    pair.shift.right_eq eq pair.shift.closing⟩

end
end GSH.Vetting
