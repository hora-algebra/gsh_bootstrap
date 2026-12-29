module

public import GSH.Mixed.ArcRanks

@[expose] public section

/-!
Strict first arrival from a marked lower endpoint. All
thresholds are relative to that endpoint. A general step
may therefore name a point in a very long interval.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section

variable {α M D : Type} {d : Nat}

namespace Arc
variable {p : Tape α M D d → Nat → Nat → Prop}

def First (p : Tape α M D d → Nat → Nat → Prop)
    (t : Tape α M D d) (i j : Nat) :=
  p t i j ∧ ¬∃ k, i≤k ∧ k<j ∧ p t i k

theorem first (h : Arc p) : Arc (First p) := by
  apply (h.two (h.between positive) (fun a b => a ∧ ¬b)).iff
  intro t i j _ _
  constructor
  · rintro ⟨k,u⟩
    exact ⟨k,fun ⟨m,l,r,v⟩ => u ⟨m,l,Nat.le_of_lt r,v,r⟩⟩
  · rintro ⟨k,u⟩
    exact ⟨k,fun ⟨m,l,_,v,r⟩ => u ⟨m,l,r,v⟩⟩

theorem searchFor {good : Tape α M D d → Prop}
    {f : Tape α M D d → Nat → Bool} {b : Tape α M D d → Nat}
    {x : Tape α M D d → Nat → Nat}
    (early : ∀ t i, i≤x t i)
    (h : Arc (fun t i j => good t ∧ x t i≤j ∧ j<b t ∧ f t j=true)) :
    Arc (fun t i j => good t ∧ j<b t ∧ GSH.Recall.first (f t) (b t) (x t i)=j) := by
  apply h.first.iff
  intro t i j _ _
  have lo := early t i
  have a := search (f t) (b t) (x t i)

  have l := a.lower
  constructor
  · rintro ⟨⟨w,k,r,s⟩,no⟩
    have u := a.least j k r s
    have m := Nat.lt_of_le_of_lt u r
    exact ⟨w,r,Nat.le_antisymm u (Nat.le_of_not_gt
      (fun y => no ⟨_,by omega,y,w,by omega,m,a.yes m⟩))⟩
  · rintro ⟨w,r,rfl⟩
    refine ⟨⟨w,by omega,r,a.yes r⟩,?_⟩
    rintro ⟨n,_,s,_,e,g,v⟩
    exact Nat.not_lt_of_ge (a.least n e g v) s

end Arc

namespace Timing
variable {good : Tape α M D d → Prop} {P : Tape α M D d → Line}
variable (h : Timing good P)
include h

theorem pick {x : Tape α M D d → Nat → Nat}
    (early : ∀ t i, i≤x t i)
    (test : Arc (fun t i j => good t ∧ x t i≤j)) :
    Arc (fun t i j => good t ∧ j<(P t).bound ∧ (P t).pick (x t i)=j) := by
  apply Arc.searchFor early
  apply (test.two (Arc.right h.live) And).iff
  intro t i j _ _
  constructor
  · rintro ⟨⟨a,b⟩,_,c⟩; exact ⟨a,b,c⟩
  · rintro ⟨a,b,c⟩; exact ⟨⟨a,b⟩,a,c⟩

theorem after (k : Nat) :
    Arc (fun t i j => good t ∧ j<(P t).bound ∧ (P t).pick (i+k)=j) :=
  h.pick (x:=fun _ i => i+k) (fun _ i => Nat.le_add_right i k)
    ((Arc.literal h.regular).two (Arc.limit k) And)

end Timing
end
end GSH.Mixed.Cold
