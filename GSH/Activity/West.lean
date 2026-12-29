module

public import GSH.Activity.Arrival

@[expose] public section

/-! Opening announcements, including the address test at the
last actual visit before a right-only declaration. -/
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
open Mix.Residues Mix.Carry

theorem adjust {m x y r d : Int} (e : x%m=y%m) :
    Mix.Carry.Close m x d r ↔ Mix.Carry.Close m y d r := by
  have k := Close.of_eq_mod e
  exact ⟨fun h => (k.symm.trans h).mono (by omega),fun h => (k.trans h).mono (by omega)⟩

def UsesWest (r : Nat) (x : Int) (u : D.W.Raw)
    (w : Journal A M (Record D M V b Aux) g.d) (i : Nat) :=
  ∀ j, F.Prior r w i j → u.sees (x-j)

def LabelWest (x : Int) (l : D.W.Mark)
    (w : Journal A M (Record D M V b Aux) g.d) (i : Nat) :=
  ∃ j, F.Prev w i j ∧ D.W.hitY (x-j) l

def OpenList (r : Nat) (x : Int) (u : Option D.W.Raw) (valid : Prop)
    (w : Journal A M (Record D M V b Aux) g.d) (i : Nat) :=
  permitted L w ∧ match u with
  | some y => F.UsesWest r x y w i
  | none => valid ∧ ∃ l, F.LabelWest x l w i ∧ F.UsesWest r x l.1 w i

theorem read_west (r : Nat) (x : Int) (u : D.W.Raw) :
    Marked (fun w i => permitted L w ∧ F.UsesWest r x u w i) := by
  have test := ((F.arc_prior r).two (Marked.position D.W.X.big).left
    (fun h a => h ∧ ¬ u.sees (x-a))).before
  apply ((Marked.word F.recorded.regular).two test (fun a b => a ∧ ¬b)).iff
  intro w i _
  have e (j : Nat) : u.sees (x-((j:Int)%D.W.X.order)) ↔ u.sees (x-j) := by
    unfold Beacon.View.sees
    rw [congr_sub (x:=x) rfl (Int.emod_emod (j:Int) D.W.X.order)]
  constructor
  · rintro ⟨a,k⟩
    refine ⟨a,fun j t => Classical.byContradiction fun h => ?_⟩
    exact k ⟨_,Nat.le_of_lt t.1,⟨a,t⟩,fun y => h ((e j).mp y)⟩
  rintro ⟨a,v⟩
  exact ⟨a,fun ⟨j,_,⟨_,p⟩,k⟩ => k ((e _).mpr (v _ p))⟩

theorem read_label (x : Int) (l : D.W.Mark) :
    Marked (fun w i => permitted L w ∧ F.LabelWest x l w i) := by
  apply (F.arc_prev.two (Marked.position D.W.Y.big).left
    (fun h y => h ∧ D.W.hitY (x-y) l)).before.iff
  intro w i _
  have e (j : Nat) : D.W.hitY (x-((j:Int)%D.W.Y.order)) l ↔ D.W.hitY (x-j) l :=
    adjust (congr_sub rfl (Int.emod_emod _ _))
  constructor
  · rintro ⟨j,_,⟨ok,k⟩,y⟩
    exact ⟨ok,j,k,(e j).mp y⟩
  rintro ⟨ok,j,k,y⟩
  exact ⟨_,Nat.le_of_lt k.1,⟨ok,k⟩,(e j).mpr y⟩

theorem read_open (r : Nat) (x : Int) (u : Option D.W.Raw) (valid : Prop) :
    Marked (F.OpenList r x u valid) := by
  cases u with
  | some y => exact F.read_west r x y
  | none =>
    have pr : Marked (fun w i => ∃ l, (permitted L w ∧ F.LabelWest x l w i) ∧
        (permitted L w ∧ F.UsesWest r x l.1 w i)) :=
      Marked.exists_of D.W.marks (fun l => (F.read_label x l).two (F.read_west r x l.1) And)
    apply (pr.map (fun e => valid ∧ e)).iff
    intro w i _
    constructor
    · rintro ⟨v,l,⟨h,k⟩,_,y⟩;exact ⟨h,v,l,k,y⟩
    rintro ⟨h,v,l,k,y⟩;exact ⟨v,l,⟨h,k⟩,h,y⟩
end Almanac
end
end GSH.Mixed.Cold
