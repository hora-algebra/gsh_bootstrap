module

public import GSH.Activity.Arrival

@[expose] public section

/-! Use the actual recorded upper endpoint, including the case
of a shortened step. A missed successor contributes all the
remaining live sites in the interval. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider Dispatch PacketSpec
open scoped Classical
noncomputable section
variable {A M V H Y E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g}
    {C : Code A M} {L : Nat}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
open Incidence
variable {U : Beacon.Tables p} {n b : Nat} {D : Beacon.Ports U n} {Aux : Type}
open GSH.Recall
variable {d : Nat} {w v : Journal A M (Record D M V b Aux) g.d} {i j h r q z : Nat}
    {a c : PortRef A M V D b Aux g.d}
namespace Almanac
variable (F : Almanac T R s C L (Record D M V b Aux))

theorem on_journal (ok : permitted L w) (live : j<(F.changed w).bound) : j≤headAt w := by
  rw [←Journal.erase_head]
  exact F.inside ok live

def Later (h : Nat) (w : Journal A M (Record D M V b Aux) g.d) (i j : Nat) :=
  i<j ∧ Attend (F.changed w) j ∧ block (F.changed w) j≤block (F.changed w) i+h

def Guarded (w : Journal A M (Record D M V b Aux) g.d) (j z : Nat) :=
  Alive (F.changed w) z ∧ j+s.δ+250*s.R≤z ∧ z≤(F.changed w).next j

def Ambient (h : Nat) (w : Journal A M (Record D M V b Aux) g.d) (i z : Nat) :=
  ∃ j, F.Later h w i j ∧ F.Guarded w j z

theorem arc_later (h : Nat) : Arc (fun w i j => permitted L w ∧ F.Later h w i j) := by
  apply ((Arc.positive.two F.recorded.attended.right And).two (F.recorded.near h) And).iff
  intro w i j _ _
  constructor
  · rintro ⟨⟨lt,ok,k⟩,_,y⟩
    exact ⟨ok,lt,k,y⟩
  rintro ⟨ok,lt,k,y⟩
  exact ⟨⟨lt,ok,k⟩,ok,y⟩

theorem arc_guarded : Arc (fun w j z => permitted L w ∧ F.Guarded w j z) := by
  apply (((Arc.right F.recorded.live).two (Arc.limit (s.δ+250*s.R)) And).two
    (F.recorded.successor.between Arc.positive) (fun a b => a ∧ ¬b)).iff
  intro w j z _ _
  constructor
  · rintro ⟨⟨⟨ok,v⟩,y⟩,e⟩
    refine ⟨ok,v,by omega,Nat.le_of_not_gt fun k => ?_⟩
    have := (F.changed w).next_adv j
    exact e ⟨_,by omega,Nat.le_of_lt k,⟨ok,Nat.lt_trans k v.1,rfl⟩,k⟩
  rintro ⟨ok,v,y,e⟩
  refine ⟨⟨⟨ok,v⟩,by omega⟩,?_⟩
  rintro ⟨m,_,_,⟨_,_,h⟩,l⟩;omega

theorem arc_ambient (h : Nat) : Arc (fun w i z => permitted L w ∧ F.Ambient h w i z) := by
  apply ((F.arc_later h).between F.arc_guarded).iff
  intro w i z _ _
  constructor
  · rintro ⟨j,_,_,⟨ok,v⟩,_,k⟩;exact ⟨ok,j,v,k⟩
  rintro ⟨ok,j,v,k⟩
  exact ⟨_,Nat.le_of_lt v.1,by have := k.2.1;omega,⟨ok,v⟩,ok,k⟩

end Almanac
end
end GSH.Mixed.Cold
