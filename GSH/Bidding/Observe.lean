module

public import GSH.Bidding.Screen
public import GSH.Dispatch.Plan

@[expose] public section

/-! A rejection with the right addresses costs one of the
opportunities already excluded in the choice of sender. -/
set_option autoImplicit false
namespace GSH.Bidding
open Mixed Mixed.Cold Mixed.Geom Geom.Tape Mixed.PacketSpec Incidence Beacon
open Avoider Recall Mix.Residues
open scoped Classical
noncomputable section
variable {A M V H Y E Aux : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {U : Tables p} {n b d L : Nat} {D : Ports U n}
    {w v : Journal A M (Record D M V b Aux) g.d} {i j h r q z : Nat}
    {a c : PortRef A M V D b Aux g.d}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {δ x y u v₀ x' y' : Int}
variable {t : Incidence.Program A M V D b Aux g.d} {l m : PortRef A M V D b Aux g.d}
namespace Screen
variable {H : Screen t L} {J : Register t L} {miss : Nat → Prop}

structure Over (H : Screen t L) (J : Register t L) (miss : Nat → Prop) (r h i : Nat) : Prop where
  near : ∀ a c, H.ask a c → J.zone a.output ∧
    distance i (J.time a.output) (Opportunity.radius h*r)
  few : Mix.Small miss 20
  complete : ∀ a c, J.Filed a c → distance i (J.time a.output) (reach h*r) →
    (¬miss a.output → H.sees a.output) ∧ (¬miss c.output → H.sees c.output)

def previous (H : Screen t L) (i : Nat) (b' : Beacon.Back p) :=
  ∃ z : PortRef A M V D b Aux g.d, z.Known L t ∧ H.sees z.output ∧ z.output<i ∧ z.back=b'

def next (H : Screen t L) (i : Nat) (f : Ahead p) :=
  ∃ z : PortRef A M V D b Aux g.d, z.Known L t ∧ H.sees z.output ∧ i<z.output ∧ z.ahead=f

namespace Over
variable (k : H.Over J miss r h i)
include k

theorem enough (e : H.ask a c) : Nonempty
    (J.book.Cites r h i (a.item c).goal (H.previous a.output) (H.next c.output)) := by
  obtain ⟨active,near⟩ := k.near _ _ e
  apply Register.Lists.cites (miss:=miss)
  refine ⟨⟨e.1,active⟩,near,k.few,?_,?_⟩
  · exact fun l m f y x no => ⟨_,f.1.ends.2.1,(k.complete _ _ f y).2 no,x,rfl⟩
  exact fun l m f y x no => ⟨_,f.1.ends.1,(k.complete _ _ f y).1 no,x,rfl⟩

omit k in
theorem passes (v : check t L H.sees a c) :
    U.admissible (H.previous a.output) (H.next c.output) (a.item c).goal := by
  constructor
  · rintro _ ⟨l,e,k,y,rfl⟩;exact (v l e k).1 y
  rintro _ ⟨l,e,k,y,rfl⟩;exact (v l e k).2 y

theorem observes {d : Int} (G : D.Family d)
    (aligned : ∀ s, G.onW s=H.onWest ∧ G.onE s=H.onEast ∧
      G.back s=H.backs ∧ G.ahead s=H.fronts ∧ (G.near s → H.middle)) :
    G.Observes J.book r h i := by
  constructor
  · intro s m
    obtain ⟨a,c,e,_,v⟩ := (aligned s).2.2.2.2 m
    exact ⟨_,_,_,k.enough e,passes v⟩
  · intro s j en
    rw [(aligned s).2.1] at en
    obtain ⟨a,c,e,m,u,rfl⟩ := en
    refine ⟨_,_,k.enough e,fun l => ?_⟩
    rw [(aligned s).2.2.1] at l
    exact passes (east m u l)
  intro s j en
  rw [(aligned s).1] at en
  obtain ⟨a,c,e,m,u,rfl⟩ := en
  refine ⟨_,_,k.enough e,fun l => ?_⟩
  rw [(aligned s).2.2.2.1] at l
  exact passes (west m u l)

end Over
end Screen
end
end GSH.Bidding
