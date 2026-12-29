module

public import GSH.Mixed.Synthetic

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open scoped Classical
open GSH.Control
noncomputable section

variable {x y i j k t e : Nat} {A : Recall.Line}
  {s : Scales} {bad mark : Nat → Prop}


namespace Thinning

def single (s : Scales) (e : Nat) : Episode Unit where
  K := 0
  T := 0
  H := 1
  large := by decide
  stop := e
  block := id
  monotone := fun h => h
  beginAt := fun _ => e-s.K
  finish := fun _ => e-s.K
  role := fun _ => .old
  hits := fun _ => e
  general := fun _ => true
  terminal := fun _ => false
  ordered := fun _ => Nat.le_refl _
  distinct := fun _ => rfl
  first := fun h => False.elim (Nat.lt_irrefl _ h)
  point := fun _ _ => rfl
  pairwise := fun h => False.elim (Nat.lt_irrefl _ h)
  weak := fun _ => False
  predicts := fun _ _ => True
  past := fun _ _ => False
  opposed := fun _ h => h.elim

def index (s : Scales) (bad mark : Nat → Prop) : Book Unit where
  E := single s
  pre := select s bad mark
  ref e _ := e
  limit := s

theorem allowed (s : Scales) (e : Nat) : (single s e).Allowed () :=
  ⟨fun _ h => False.elim (Nat.lt_irrefl _ h),fun h => Role.noConfusion h,
    fun _ h => Role.noConfusion h.1⟩

theorem won (late : s.K≤e) : (single s e).Wins () := by
  have := s.slack
  exact ⟨allowed _ _,⟨show e-s.K<e by omega,Nat.le_refl _,nofun,nofun⟩,
    fun _ _ _ _ _ => trivial⟩

variable (g : Thinning s bad mark)
include g

theorem incoming (m : mark x) : (index s bad mark).Incoming x () x := by
  have late := g.start _ (g.records _ m)
  refine ⟨won late,rfl,rfl,show x-s.K+s.K≤x by omega,Nat.le_refl _,?_,Nat.le_refl _,?_,?_⟩
  · exact Nat.le_add_right _ _
  · exact Nat.le_add_right _ _
  · intro u h k
    change x-s.K<u at h
    exact (g.near (g.records x m) (y:=u) (by omega) (by omega)).symm.trans (g.marked m)

theorem charged (b : bad x) :
    (index s bad mark).Charge (select s bad mark x) () x := by
  let e := select s bad mark x
  obtain ⟨m,h,j⟩ := g.centered b
  have k := g.start e m
  have := s.slack
  have := s.overlap
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · intro u l r
    change e-s.K<u at l
    exact (g.near b (y:=u) (by unfold e at *;omega) (by omega)).symm
  · change e-s.K+s.K≤x+s.a+2
    unfold e at *;omega
  · change e≤x+s.a
    unfold e at *;omega
  · change x≤e+s.c+2
    unfold e at *;omega
  exact ⟨allowed _ _,rfl,fun _ _ _ _ => trivial⟩

theorem lost (b : bad x) : (index s bad mark).Lost x :=
  ⟨_,_,_,g.charged b,Nat.le_refl _,Nat.le_add_right _ _⟩

theorem linked (P : Recall.Path A) (h : ∀ x,x≤P.last → P.general x → mark x)
    (room : i+j≤P.last) :
    Opportunity.Linked (index s bad mark) P i j := by
  constructor
  · exact fun x _ u y => ⟨x,(),g.incoming (h _ (by omega) y)⟩
  intro x y _ w _ u v
  change select s bad mark x≠select s bad mark y
  rw [g.marked (h _ (by omega) u),g.marked (h _ (by omega) v)]
  exact Nat.ne_of_lt w

end Thinning
end
end GSH.Mixed.Cold

