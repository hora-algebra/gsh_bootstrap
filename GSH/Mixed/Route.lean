module

public import GSH.Mixed.Paid

@[expose] public section

/-!
The default progression through a historical birth. Adding
compulsory stops at attained payments is enough to describe
all previous shortened arrivals. Neither the angular tape nor
the cost changes. On the unspent continuation the ordinary rule
is recovered pointwise.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}


namespace Journal
variable {w t r : Journal α M D d} {x y z : Tape α M D d} {i j k m n : Nat}

variable (P : Line)

def route (w : Journal α M D d) : Line :=
  { P with
    post := fun i => P.post i || (P.site i && decide (Paid w i))
    marked := by
      intro i h k
      simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at k
      exact k.elim (P.marked i h) And.left }

@[simp] theorem post (i : Nat) : (route P w).post i=true ↔ P.post i ∨ (P.site i ∧ Paid w i) :=
  by simp [route]

@[simp] theorem cost (w : Journal α M D d) (δ i : Nat) :
    (route P w).clock δ i=P.clock δ i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Line.clock_succ,Line.clock_succ,ih];rfl

theorem paid_site (h : Alive P i) (k : Paid w i) :
    ∃ j, (route P w).chart.step (P.pick 0) j=i := by
  have early : P.pick 0≤i := (search _ _ _).least _ (Nat.zero_le _) h.1 h.2
  have c := (route P w).must (show i<(route P w).bound from h.1)
    ((post P _).mpr (Or.inr ⟨h.2,k⟩))
  exact (route P w).chart.reaches c early

theorem after (w : Journal α M D d) (x : Tape α M D d) :
    (route P (w++plain x)).Common P (headAt w) := by

  refine ⟨rfl,fun _ _ _ => rfl,?_,fun _ _ => rfl,rfl⟩
  intro i hi _
  have e : ¬ Paid w i := fun p => Nat.not_le_of_lt hi p.bounds.2
  simp [route,full,e]

theorem next (w : Journal α M D d) (x : Tape α M D d) (l : headAt w≤i) :
    (route P (w++plain x)).next i=P.next i := (after P w x).successor l

theorem continue_on (w : Journal α M D d) (x : Tape α M D d) (l : headAt w≤i) (k : Nat) :
    (route P (w++plain x)).chart.step i k=P.chart.step i k := (after P w x).orbit l k

end Journal

namespace Almanac
variable {T : Action α M V} {R : Raw α g} {C : Code α M}
variable (F : Almanac T R s C L D)

def changed (w : Journal α M D g.d) := Journal.route (F.line (Journal.erase w)) w

abbrev permitted (L : Nat) (w : Journal α M D d) := WellFormed L (Journal.erase w)

include F in
theorem tagged_letters : Listed (Symbol (α × Bool) M D g.d) :=
  Symbol.listed _ (R.letter,false) (F.ha.prod PacketSpec.bools) F.hm F.hd

theorem marked_live : Probe (fun w => fun i => permitted L w ∧ Alive (F.changed w) i) := by
  have a : Marked (fun w i => permitted L w ∧ Alive (F.changed w) i) :=
    F.cold.live.current.erase
  apply a.bounded
  intro w i h
  have b := F.within _ h.1
  rw [Journal.erase_head] at b
  have e : i<F.stop (Journal.erase w) := h.2.1
  omega

theorem marked_post :
    Probe (fun w i => permitted L w ∧ i<(F.changed w).bound ∧ (F.changed w).post i=true) := by
  have a := F.cold.post.current.erase.two (F.marked_live.current.two Journal.paid And) Or
  apply (a.iff ?_).bounded
  · intro w i h
    have b := F.within _ h.1
    rw [Journal.erase_head] at b
    have e : i<F.stop (Journal.erase w) := h.2.1
    omega
  intro w i _
  rw [changed,Journal.post]
  constructor
  · rintro (⟨k,b,p⟩|⟨⟨k,b,q⟩,r⟩)
    · exact ⟨k,b,.inl p⟩
    exact ⟨k,b,.inr ⟨q,r⟩⟩
  · rintro ⟨k,b,h|⟨q,r⟩⟩
    · exact .inl ⟨k,b,h⟩
    exact .inr ⟨⟨k,b,q⟩,r⟩

def recorded : Progression (permitted L) F.changed s.δ where
  symbols := F.tagged_letters
  regular := F.cold.regular.via Journal.forgotten
  live := F.marked_live
  delayed _ _ := rfl
  threshold := F.cold.threshold.erase
  post := F.marked_post

end Almanac
end
end GSH.Mixed.Cold
