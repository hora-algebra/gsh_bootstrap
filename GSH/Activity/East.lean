module

public import GSH.Activity.Daybreak
public import GSH.Activity.Anchor

@[expose] public section

/-! All possible effective anchors after the finish are covered.
The one-sided microscopic label must have a genuine witness
by a live visit within the prescribed horizon. -/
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
open Mix.Microscopic
variable {B : GSH.Orbit.Lamp A} (Z : D.E.Coarse B.k)
open Mix.Residues

def UsesEast (h : Nat) (x : Int) (u : D.E.Raw)
    (w : Journal A M (Record D M V b Aux) g.d) (i : Nat) :=
  ∀ z, F.Ambient h w i z → u.sees (z-x)

def LabelEast (k : Int) (l : D.E.Mark)
    (w : Journal A M (Record D M V b Aux) g.d) (i : Nat) :=
  ∃ j, F.Later 10 w i j ∧ ∃ x : Nat, (x:Int)=(i:Int)+k ∧ x≤j ∧
    Daybreak (D:=D) (B:=B) Z s.δ R.letter l w x j

theorem read_east (h : Nat) (k : Int) (u : D.E.Raw) :
    Marked (fun w i => permitted L w ∧ F.UsesEast h (i+k:Int) u w i) := by
  have pos := D.E.X.big
  have rs := (Marked.position pos (α:=A × Bool) (M:=M) (D:=Record D M V b Aux) (d:=g.d))
  have test := ((F.arc_ambient h).two (rs.left.two rs.right
    (fun i z => u.sees (z-(i+k)))) (fun h a => h ∧ ¬a)).after
  apply ((Marked.word F.recorded.regular).two test (fun a b => a ∧ ¬b)).iff
  intro w i _
  have e (j : Nat) :
      u.sees ((j:Int)%D.E.X.order-((i:Int)%D.E.X.order+k)) ↔ u.sees (j-(i+k:Int)) := by
    unfold Beacon.View.sees
    rw [congr_sub (Int.emod_emod _ _) (congr_add (Int.emod_emod _ _) rfl)]
  constructor
  · rintro ⟨a,v⟩
    refine ⟨a,fun j t => Classical.byContradiction fun no => ?_⟩
    have z : i≤j := by obtain ⟨n,⟨l,_⟩,_,b,_⟩ := t;omega
    have b : j≤headAt w := by obtain ⟨n,_,k⟩ := t;exact F.on_journal a k.1.1
    exact v ⟨_,z,b,⟨a,t⟩,fun y => no ((e j).mp y)⟩
  rintro ⟨a,v⟩
  exact ⟨a,fun ⟨j,_,_,⟨_,p⟩,k⟩ => k ((e _).mpr (v _ p))⟩

theorem read_micro (k : Int) (l : D.E.Mark) :
    Marked (fun w i => permitted L w ∧ F.LabelEast (B:=B) Z k l w i) := by
  apply ((F.arc_later 10).two
    ((daybreak (D:=D) (B:=B) Z F.ha s.δ R.letter l).displaced k) And).after.iff
  intro w i _
  constructor
  · rintro ⟨j,_,_,⟨ok,f⟩,p⟩;exact ⟨ok,j,f,p⟩
  rintro ⟨ok,j,f,p⟩
  exact ⟨_,Nat.le_of_lt f.1,F.on_journal ok f.2.1.1,⟨ok,f⟩,p⟩

end Almanac
end
end GSH.Mixed.Cold
