module

public import GSH.Mixed.Ballot

@[expose] public section

/-!
The individual proposal and the elementary rejections from a
second record. A rejection does not require the obstructing
record to be eligible to win, or even to possess a valid hit.
-/
set_option autoImplicit false
namespace GSH.Control.Episode
variable {I : Type} (E : Episode I)

def Qualified (i : I) := E.Timely i ∧ (E.role i=.slot → E.terminal i=false → E.weak i)

def Challenge (i j : I) :=
  (E.finish j<E.beginAt i ∧ ¬E.near j i ∧ ¬E.past i j) ∨
  (E.adjacent i j ∧ E.weak j) ∨
  (E.finish i<E.beginAt j ∧ E.beginAt j<E.hits i ∧
    ¬E.near i j ∧ ¬E.skip i j ∧ ¬E.predicts i j)

theorem outcome (i : I) :
    E.Wins i ↔ E.Qualified i ∧ ¬∃ j, E.Challenge i j := by
  classical
  constructor
  · rintro h
    refine ⟨⟨h.toTimely,h.low⟩,?_⟩
    rintro ⟨j,⟨a,b,c⟩|⟨a,b⟩|⟨a,b,c,d,e⟩⟩
    · exact c (h.earlier j a b)
    · exact h.high j a b
    · exact e (h.tests j a b c d)
  · rintro ⟨⟨time,weak⟩,enough⟩
    refine ⟨⟨?_,weak,?_⟩,time,?_⟩
    · exact fun j a b => Classical.byContradiction (fun c => enough ⟨j,.inl ⟨a,b,c⟩⟩)
    · exact fun j a b => enough ⟨j,.inr (.inl ⟨a,b⟩)⟩
    · exact fun j a b c d =>
        Classical.byContradiction (fun e => enough ⟨j,.inr (.inr ⟨a,b,c,d,e⟩)⟩)

end GSH.Control.Episode

namespace GSH.Mixed.Hot.Desk
open GSH.Pay GSH.Avoider GSH.Mixed.Cold
open scoped Classical
noncomputable section
variable {α M V D P U I K J Q : Type} {d : Nat}
variable {F : Rules α M D P U I K V d} (B : Desk F Q J)

def action (m : Seat α M D P U K d) (i : I) (v : GSH.Pay.Answer K U) : Remedy Q V :=
  (if (F.page m.state).ends i then none else some (B.origin m i v),
    (F.page m.state).correction i)

def Request (m : Seat α M D P U K d) (b : Nat) (i : I) (v : GSH.Pay.Answer K U) :=
  B.Active m b i ∧ (F.board m.state).E.Qualified i ∧
    ((F.board m.state).action i).run F.limits m.tape=some v

theorem decision (m : Seat α M D P U K d) (b : Nat) (i : I) (v : GSH.Pay.Answer K U) :
    B.focus m b=some (i,v) ↔ B.Request m b i v ∧
      ¬∃ j, (F.board m.state).E.Challenge i j := by
  rw [focus,(F.board m.state).local_iff,(F.board m.state).E.outcome]
  unfold Request Active
  exact ⟨fun h => ⟨⟨h.1,h.2.1.1,h.2.2⟩,h.2.1.2⟩,
    fun h => ⟨h.1.1,⟨h.1.2.1,h.2⟩,h.1.2.2⟩⟩

end
end GSH.Mixed.Hot.Desk
