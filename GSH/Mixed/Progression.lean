module

public import GSH.Mixed.First

@[expose] public section

/-!
Finite observation of the ordinary progression, including
the two searches of the threshold and the compulsory override.
A missed value is never treated as the first real site beyond
the exclusive bound.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section

variable {α M D : Type} {d : Nat}
variable {good : Tape α M D d → Prop} {P : Tape α M D d → Line}

structure Progression (good : Tape α M D d → Prop) (P : Tape α M D d → Line)
    (δ : Nat) extends Timing good P where
  delayed : ∀ t, good t → (P t).delay=5*δ
  threshold : Arc (fun t i j => good t ∧ (P t).theta i≤j)
  post : Probe (fun t i => good t ∧ i<(P t).bound ∧ (P t).post i=true)

namespace Progression
variable {δ : Nat} (p : Progression good P δ)

include p

theorem first :
    Arc (fun t i j => good t ∧ j<(P t).bound ∧ (P t).probe i=j) :=
  p.pick (fun t i => Nat.le_of_lt ((P t).ahead i)) p.threshold

theorem ordinary :
    Arc (fun t i j => good t ∧ j<(P t).bound ∧ (P t).ordinary i=j) := by
  apply (p.first.between (p.after (5*δ))).iff
  intro t i j le _
  constructor
  · rintro ⟨m,_,_,⟨a,_,rfl⟩,_,b,c⟩
    exact ⟨a,b,by rw [Line.ordinary,p.delayed t a];exact c⟩
  · rintro ⟨a,b,c⟩
    have hi : min ((P t).probe i+(P t).delay) (P t).bound ≤ j :=
      c ▸ (show min _ _ ≤ (P t).ordinary i from (search _ _ _).lower)

    have lo : min ((P t).theta i) (P t).bound ≤ (P t).probe i := (search _ _ _).lower
    have := (P t).ahead i
    rw [Line.ordinary,p.delayed t a] at c
    exact ⟨_,by omega,by omega,⟨a,by omega,rfl⟩,a,b,c⟩

theorem forced :
    Arc (fun t i j => good t ∧ j<(P t).bound ∧ (P t).force i=j) := by
  apply Arc.searchFor (x:=fun _ i => i+1) (fun _ i => Nat.le_succ i)
  apply ((Arc.right p.post).two Arc.positive And).iff
  intro t i j _ _
  constructor
  · rintro ⟨⟨h,x,y⟩,z⟩
    exact ⟨h,z,x,y⟩
  · rintro ⟨h,x,y,z⟩
    exact ⟨⟨h,y,z⟩,x⟩

theorem successor :
    Arc (fun t i j => good t ∧ j<(P t).bound ∧ (P t).next i=j) := by
  apply (p.ordinary.two p.forced Or).first.iff
  intro t i j le _
  by_cases live : j<(P t).bound
  · have lo : min ((P t).theta i) (P t).bound ≤ (P t).probe i := (search _ _ _).lower
    have hi : min ((P t).probe i+(P t).delay) (P t).bound ≤ (P t).ordinary i :=
      (search _ _ _).lower
    have force : min (i+1) (P t).bound ≤ (P t).force i := (search _ _ _).lower
    have := (P t).ahead i
    rw [Line.next,ite_eq_left (Nat.lt_of_le_of_lt le live)]
    constructor

    · rintro ⟨yes,no⟩
      have h : good t := yes.elim And.left And.left
      have u : j≤(P t).ordinary i := Nat.le_of_not_gt
        (fun bad => no ⟨_,by omega,bad,.inl ⟨h,by omega,rfl⟩⟩)
      have v : j≤(P t).force i := Nat.le_of_not_gt
        (fun bad => no ⟨_,by omega,bad,.inr ⟨h,by omega,rfl⟩⟩)
      exact ⟨h,live,by rcases yes with ⟨_,_,e⟩|⟨_,_,e⟩ <;> omega⟩
    · rintro ⟨h,b,k⟩
      constructor
      · by_cases r : (P t).ordinary i=j
        · exact .inl ⟨h,b,r⟩
        exact .inr ⟨h,b,by omega⟩
      · rintro ⟨a,_,early,⟨_,_,e⟩|⟨_,_,e⟩⟩ <;> omega
  · simp [Arc.First,live]

end Progression
end
end GSH.Mixed.Cold
