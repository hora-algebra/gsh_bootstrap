module

public import GSH.Mixed.Route

@[expose] public section

/-!
The set of all default visits is a regular marked language,
uniformly over unbounded numbers of steps. The kernel operation
is transitive closure of a forward relation on the *same*
decorated tape, quantified over common contexts.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

variable {good : Tape α M D d → Prop} {P : Tape α M D d → Line}
    {δ : Nat} {t : Tape α M D d} {i j k m : Nat}

def Orbit (A : Line) (i j : Nat) := j<A.bound ∧ ∃ n, A.chart.step i n=j
def Attend (A : Line) (j : Nat) := Orbit A (A.pick 0) j

namespace Orbit
variable {A : Line}

theorem le (h : Orbit A i j) : i≤j := by
  obtain ⟨_,n,rfl⟩ := h
  exact A.chart.order_time (Nat.zero_le _) _

theorem past (h : Orbit A i j) : i<A.bound := Nat.lt_of_le_of_lt h.le h.1

theorem alive (h : Orbit A i j) (start : A.site i) : Alive A j := by
  obtain ⟨live,n,rfl⟩ := h
  refine ⟨live,?_⟩
  cases n with
  | zero => exact start
  | succ n => exact A.iterate_sites (by omega) live

theorem add (h : Orbit A i j) (k : Orbit A j m) : Orbit A i m := by
  obtain ⟨_,n,rfl⟩ := h
  obtain ⟨v,l,rfl⟩ := k
  exact ⟨v,n+l,A.chart.step_add _ _ _⟩

theorem suffix (h : Orbit A i j) (l : Orbit A i k) (after : j≤k) : Orbit A j k := by
  obtain ⟨_,n,rfl⟩ := h
  obtain ⟨v,m,rfl⟩ := l
  exact ⟨v,m-n,by rw [←A.chart.step_add,Nat.add_sub_of_le (A.chart.time_iff.mp after)]⟩

theorem one (a : j<A.bound) (k : A.next i=j) : Orbit A i j := ⟨a,1,k⟩

theorem refl (a : i<A.bound) : Orbit A i i := ⟨a,0,rfl⟩

theorem post (h : Alive A k) (m : A.post k) (late : i≤k) : Orbit A i k :=
  ⟨h.1,A.chart.reaches (A.must h.1 m) late⟩

end Orbit

theorem Attend.alive {A : Line} (h : Attend A i) : Alive A i :=
  Orbit.alive h ((search _ _ _).yes (Orbit.past h))

namespace Progression
def realNext (good : Tape α M D d → Prop) (P : Tape α M D d → Line)
    (t : Tape α M D d) (i j : Nat) :=
  good t ∧ j<(P t).bound ∧ (P t).next i=j

theorem travel (live : good t) (p : Orbit (P t) i j) :
    Trail (realNext good P) t i j := by
  obtain ⟨hi,n,rfl⟩ := p
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    have lt : (P t).chart.step i n<(P t).chart.step i (n+1) := (P t).next_adv _
    exact (ih (Nat.lt_trans lt hi)).join (.single lt ⟨live,hi,rfl⟩)

theorem traveled (h : Trail (realNext good P) t i j) (b : i<(P t).bound) :
    Orbit (P t) i j := by
  induction h with
  | refl => exact .refl b
  | step _ k _ ih => exact (Orbit.one k.2.1 k.2.2).add (ih k.2.1)

variable (h : Progression good P δ)
include h

theorem attended :
    Marked (fun t j => good t ∧ Attend (P t) j) := by
  have a := (h.toTiming.after 0).initial
  have b : Arc (realNext good P) := h.successor
  apply ((a.left.two b.walk And).before).iff
  intro t j _
  constructor
  · rintro ⟨i,_,⟨k,e,w⟩,l⟩
    simp only [Nat.zero_add] at w
    subst i
    exact ⟨k,traveled l e⟩
  rintro ⟨k,e⟩
  exact ⟨_,Orbit.le e,⟨k,Orbit.past e,rfl⟩,travel k e⟩

theorem linked : Arc (fun t i j => good t ∧ Attend (P t) i ∧ Orbit (P t) i j) := by
  apply (h.attended.left.two h.attended.right And).iff
  intro t i j le _
  constructor
  · rintro ⟨⟨g,s⟩,_,e⟩
    exact ⟨g,s,Orbit.suffix s e le⟩
  rintro ⟨g,s,e⟩
  exact ⟨⟨g,s⟩,g,Orbit.add s e⟩

end Progression
end
end GSH.Mixed.Cold
