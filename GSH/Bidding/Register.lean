module

public import GSH.Bidding.RawSlot

@[expose] public section

/-! Fix the entire collection of raw alternatives on the
protected part before selecting any high position. A zone may
be specified by the output index of its first incidence. -/
set_option autoImplicit false
namespace GSH.Bidding
open Mixed Mixed.Cold Mixed.Geom Geom.Tape Mixed.PacketSpec Incidence Beacon
open Avoider Recall Mix.Residues
open scoped Classical
noncomputable section
variable {A M V H Y E Aux : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {U : Tables p} {n b d L : Nat} {D : Ports U n}
    {w v : Journal A M (Record D M V b Aux) g.d} {i j h r q z k : Nat}
    {a c : PortRef A M V D b Aux g.d}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {δ x y u v₀ x' y' : Int}
variable {t : Incidence.Program A M V D b Aux g.d} {l m : PortRef A M V D b Aux g.d}

structure Register (t : Incidence.Program A M V D b Aux g.d) (L : Nat) where
  large : 3*g.d<L
  zone : Nat → Prop
  time : Nat → Nat

namespace Register
variable (J : Register t L)

def Filed (a c : PortRef A M V D b Aux g.d) :=
  RawSlot L t a c ∧ J.zone a.output

def has (i : Nat) :=
  ∃ v : PortRef.Pair A M V D b Aux g.d, J.Filed v.1 v.2 ∧ index v.1 v.2=i

def book : Catalog p where
  actual := J.has
  place i := J.time (i/3)
  goal i := if e : J.has i then
    (e.choose.1.item e.choose.2).goal else .first 0 ⟨0,by omega⟩ 0

variable {J}

theorem Filed.real (e : J.Filed a c) : J.book.actual (index a c) := ⟨(a,c),e,rfl⟩

theorem Filed.read (e : J.Filed a c) : J.book.goal (index a c)=(a.item c).goal := by
  have k : J.has (index a c) := e.real
  simp only [book,dite_eq_left k]
  obtain ⟨f,y⟩ := k.choose_spec
  obtain ⟨l,r⟩ := f.1.unique e.1 J.large y
  rw [l,r]

theorem time_at (J : Register t L) (a c : PortRef A M V D b Aux g.d) :
    J.book.place (index a c)=J.time a.output := by
  unfold book
  dsimp only
  rw [show index a c/3=a.output by unfold index;omega]

theorem Filed.another (e : J.Filed a c) (o : J.book.other r h i (index a c) j) :
    ∃ l m, J.Filed l m ∧ index l m=j ∧
      distance i (J.time l.output) (reach h*r) ∧
      (a.item c).goal.sign=(l.item m).goal.sign := by
  obtain ⟨⟨l,m⟩,f,k⟩ := o.1
  change index l m=j at k
  subst j
  have g := o.2
  change J.Filed l m at f
  rw [J.time_at,e.read,f.read] at g
  exact ⟨l,m,f,rfl,g⟩

end Register
end
end GSH.Bidding
