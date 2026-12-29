module

public import GSH.Activity.AtPort

@[expose] public section

/-! An unshortened arrival is detected on the actual recorded
route using the ordinary endpoint of its preceding step. -/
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

def RegularArrival (w : Journal A M (Record D M V b Aux) g.d) (j : Nat) :=
  Attend (F.changed w) j ∧
  ((F.line (Journal.erase w)).pick 0=j ∨
    ∃ i, i<j ∧ Attend (F.changed w) i ∧ (F.line (Journal.erase w)).next i=j)

theorem marked_arrival :
    Marked (fun w i => permitted L w ∧ F.RegularArrival w i) := by
  have a := (F.cold.after 0).initial.erase
  have h := ((Arc.positive.two F.recorded.attended.left And).two F.cold.successor.erase And).before
  apply (F.recorded.attended.two (a.two h Or) And).iff
  intro w j _
  constructor
  · rintro ⟨⟨l,k⟩,⟨_,_,p⟩|⟨i,_,⟨y,_,f⟩,_,_,m⟩⟩
    · exact ⟨l,k,.inl p⟩
    exact ⟨l,k,.inr ⟨i,y,f,m⟩⟩
  rintro ⟨l,k,e|⟨i,y,f,m⟩⟩
  · exact ⟨⟨l,k⟩,.inl ⟨l,k.1,e⟩⟩
  exact ⟨⟨l,k⟩,.inr ⟨_,Nat.le_of_lt y,⟨y,l,f⟩,l,k.1,m⟩⟩

def Prev (w : Journal A M (Record D M V b Aux) g.d) (i j : Nat) :=
  j<i ∧ F.RegularArrival w j ∧ block (F.changed w) i=block (F.changed w) j

theorem arc_prev : Arc (fun w j i => permitted L w ∧ F.Prev w i j) := by
  apply ((Arc.positive.two F.marked_arrival.left And).two (F.recorded.clock_age 0) And).iff
  intro w j i _ _
  constructor
  · rintro ⟨⟨e,k,h⟩,_,m⟩
    exact ⟨k,e,h,by omega⟩
  rintro ⟨k,e,h,m⟩
  exact ⟨⟨e,k,h⟩,k,by omega⟩

def Prior (r : Nat) (w : Journal A M (Record D M V b Aux) g.d) (i j : Nat) :=
  j<i ∧ Attend (F.changed w) j ∧ block (F.changed w) i≤block (F.changed w) j+r

theorem arc_prior (r : Nat) : Arc (fun w j i => permitted L w ∧ F.Prior r w i j) := by
  apply ((Arc.positive.two F.recorded.attended.left And).two (F.recorded.near r) And).iff
  intro w j i _ _
  constructor
  · rintro ⟨⟨e,k,h⟩,_,m⟩
    exact ⟨k,e,h,m⟩
  rintro ⟨k,e,h,m⟩
  exact ⟨⟨e,k,h⟩,k,m⟩

end Almanac
end
end GSH.Mixed.Cold
