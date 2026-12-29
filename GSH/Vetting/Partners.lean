module

public import GSH.Vetting.History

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

abbrev Partners (U : Tables p) (b : Nat) :=
  Option (Gap b) → Color p → U.Point → Prop

def partners (F : Almanac T R s C L (Record D M V b Aux))
    (t : Incidence.Program A M V D b Aux g.d) (i h c : Nat)
    (trim : Fin (3*g.d+1)) : Partners U b :=
  fun ξ u m => ∃ l : PortRef A M V D b Aux g.d,
    l.Known L t ∧ l.output<i ∧ within F t i (short h) l.output ∧
    l.saved.left.weak=u ∧ U.unit (l.left-i)=m ∧
    l.output≤c ∧ l.kind.left ∧ l.kind.right=false ∧
    ∃ y x z, Incidence.near l.saved.y (3*g.d) y ∧ Incidence.near ξ (3*g.d) x ∧
      l.output≤z ∧ c≤z ∧ z+y=l.output+l.data.val.endTrim.val ∧ z+trim.val=c+x

theorem follows (known : WestReading F t u i) (c : Nat)
    (trim : Fin (3*g.d+1)) :
    partners F t i h c trim=partners F u i h c trim := by
  funext ξ v m
  apply propext
  constructor
  · rintro ⟨l,k,early,d,rest⟩
    exact ⟨l,k.from_smooth known.same early,early,(known.range early _).mp d,rest⟩
  rintro ⟨l,k,early,d,rest⟩
  exact ⟨l,k.from_smooth known.same.symm early,early,(known.range early _).mpr d,rest⟩

def available (F : Almanac T R s C L (Record D M V b Aux))
    (t : Incidence.Program A M V D b Aux g.d) (i h : Nat)
    (e : PortRef A M V D b Aux g.d) :=
  partners F t i h e.input e.data.val.startTrim e.saved.x

theorem acquired (pos : FirstRole L t i e)
    (axes : Axis F t miss i anchor) (mate : l.Mate e L t)
    (aimed : aim F t miss i anchor h l.output) :
    available F t i h e l.saved.left.weak (U.unit (l.left-i)) := by
  have early : l.output<i := by
    apply Nat.lt_of_not_ge
    intro no
    exact Nat.not_le_of_gt (mate.order F.length_pos) (pos.first _ mate.1 no)
  obtain ⟨k,m,_,_,why⟩ := mate.2.2.2
  exact ⟨l,mate.1,early,(west_select axes mate.1 early h).mp aimed,rfl,rfl,mate.2.2.1,k,m,why⟩

theorem recover (pos : FirstRole L t i e) (kind : e.kind.left=false ∧ e.kind.right)
    {v : Color p} {m : U.Point} (yes : available F t i h e v m) :
    ∃ l : PortRef A M V D b Aux g.d, l.Mate e L t ∧ aim F t miss i anchor h l.output ∧
      l.saved.left.weak=v ∧ U.unit (l.left-i)=m := by
  obtain ⟨l,k,early,d,u,n,r,a,b,z⟩ := yes
  exact ⟨l,⟨k,pos.known,r,a,b,kind.1,kind.2,z⟩,.inr (.inl ⟨early,d⟩),u,n⟩

end
end GSH.Vetting
