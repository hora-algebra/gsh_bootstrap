module

public import GSH.Mixed.Geom.Parallel

@[expose] public section

/-!
A possibly unreported designated center is harmless in the right
suffix when it agrees with the ordinary aligned center and its
compulsory bit (if present) ends a pure stretch beginning near
the contact. The other centers may instead be tracked explicitly.
-/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.Recall
open Tape
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {B : Timeline T R s C L D'}
  {a b k x y z i n : Nat}

def Covered (A : Timeline T R s C L D) (a i : Nat) (U : Port A.text (a+i)) : Prop :=
  U.place + ordinaryOffset R A.observed (a+i) (100*s.R) = a+i ∧
  (U.forced → ∃ m, m ≤ a+180*s.R ∧ GSH.Sites.Low s A.observed m (a+i))

def Answers (A : Timeline T R s C L D) (B : Timeline T R s C L D') (a b i : Nat) : Prop :=
  ∀ U : Port A.text (a+i),
    (∃ V' : Port B.text (b+i), U.place+b=V'.place+a ∧ (U.forced ↔ V'.forced)) ∨
      Covered A a i U

structure Shield (A : Timeline T R s C L D) (B : Timeline T R s C L D') (a b : Nat) : Prop
    extends Parallel A B a b where
  forward : ∀ i, 110*s.R ≤ i → broken T R s A.text (a+i) → Answers A B a b i
  reverse : ∀ i, 110*s.R ≤ i → broken T R s B.text (b+i) → Answers B A b a i

namespace Shield
variable (h : Shield A B a b)
include h

theorem symm : Shield B A b a := ⟨h.toParallel.symm,h.reverse,h.forward⟩

theorem adjust (late : 110*s.R ≤ i) (hit : broken T R s A.text (a+i)) :
    Tape.adjust T R s A.text (a+i)+b=Tape.adjust T R s B.text (b+i)+a := by
  have there := h.toParallel.broken (by omega) hit
  have off := h.toParallel.ordinary (by omega) hit
  have capA := ordinary_small R A.observed (a+i) (100*s.R)
  have capB := ordinary_small R B.observed (b+i) (100*s.R)
  unfold Timeline.observed at off capA capB
  have := A.space.facts
  by_cases seen : Nonempty (Port A.text (a+i))
  · obtain ⟨U⟩ := seen
    rw [U.adjust_eq A.syntax_ok A.space.facts.2.2.2.1]
    rcases h.forward i late hit U with ⟨V',e,_⟩|old
    · rw [V'.adjust_eq B.syntax_ok B.space.facts.2.2.2.1]
      exact e
    · by_cases found : Nonempty (Port B.text (b+i))
      · obtain ⟨V'⟩ := found
        rw [V'.adjust_eq B.syntax_ok B.space.facts.2.2.2.1]
        rcases h.reverse i late there V' with ⟨U',e,_⟩|old'
        · rw [U'.unique U A.syntax_ok A.space.facts.2.2.2.1] at e
          exact e.symm
        · have left := old.1
          have right := old'.1
          unfold Timeline.observed at left right
          omega
      · have left := old.1
        unfold Timeline.observed at left
        rw [there.ordinary found]
        omega
  · rw [hit.ordinary seen]
    by_cases found : Nonempty (Port B.text (b+i))
    · obtain ⟨V'⟩ := found
      rw [V'.adjust_eq B.syntax_ok B.space.facts.2.2.2.1]
      rcases h.reverse i late there V' with ⟨U',_,_⟩|old'
      · exact (seen ⟨U'⟩).elim
      · have right := old'.1
        unfold Timeline.observed at right
        omega
    · rw [there.ordinary found]
      omega

theorem center (late : 140*s.R ≤ z) (use : A.chart.center (a+z)) :
    B.chart.center (b+z) := by
  change Tape.center T R s A.text (a+z) at use
  obtain ⟨c,hit,eq⟩ := use
  have := A.space.facts
  have near := adjust_close T R s A.text c
  have late' : 110*s.R ≤ c-a := by omega
  rw [show c=a+(c-a) by omega] at hit eq
  have same := h.adjust late' hit
  exact ⟨b+(c-a),h.toParallel.broken (by omega) hit,by omega⟩

theorem unmatched (late : 140*s.R ≤ z) (use : A.chart.compulsory (a+z))
    (missing : ¬ B.chart.compulsory (b+z)) :
    ∃ m, m ≤ a+180*s.R ∧ GSH.Sites.Low s A.observed m (A.ends.br (a+z)) := by
  change Tape.compulsory T R s A.text (a+z) at use
  obtain ⟨c,hit,e,U,yes⟩ := use
  have := A.space.facts
  have near := adjust_close T R s A.text c
  have late' : 110*s.R ≤ c-a := by omega
  have eq : c=a+(c-a) := by omega
  have endAt : A.ends.br (a+z) = c := by
    change Tape.br T R s A.text (a+z) = c
    rw [←e,hit.br_eq A.space]
  generalize v : c-a = i at eq late'
  rw [eq] at endAt hit e
  revert U
  rw [eq]
  intro U yes
  rcases h.forward i late' hit U with ⟨V',_,agree⟩|old
  · have same := h.adjust late' hit
    exact (missing ⟨b+i,h.toParallel.broken (by omega) hit,by omega,V',agree.mp yes⟩).elim
  · rw [endAt]
    exact old.2 yes

end Shield
end
end GSH.Mixed.Geom
