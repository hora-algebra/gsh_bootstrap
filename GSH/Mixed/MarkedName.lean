module

public import GSH.Mixed.Progression

@[expose] public section

/-!
Testing an actual orbit hit or a general hit by its default
reference and true one-based ordinal in §21. No comparison
between two unrestricted variable lengths occurs.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section

variable {α M D : Type} {d : Nat}
variable {good : Tape α M D d → Prop} {P : Tape α M D d → Line}
variable {δ : Nat}

namespace Timing
variable (H : Timing good P)
include H

theorem report (δ n : Nat) :
    Arc (fun t i j => good t ∧ Alive (P t) j ∧ i<j ∧
      (P t).clock δ i+1000*δ≤(P t).clock δ j ∧
      (P t).clock δ j≤(P t).clock δ i+2000*δ ∧
      n=(P t).rank δ ((P t).clock δ i+1000*δ) j+1) := by
  apply (((H.ordinal δ (1000*δ) n).two Arc.positive And).two
    ((H.coverage δ (1000*δ)).two (H.within δ (2000*δ)) And) And).iff
  intro t i j _ _
  constructor
  · rintro ⟨⟨⟨⟨h,y⟩,o⟩,b⟩,⟨_,a⟩,_,c⟩
    exact ⟨h,y,b,a,c,o⟩
  · rintro ⟨h,y,b,a,c,o⟩
    exact ⟨⟨⟨⟨h,y⟩,o⟩,b⟩,⟨h,a⟩,h,c⟩

theorem menu (δ m n : Nat) :
    Arc (fun t i j => good t ∧
      (P t).Visible δ ((P t).pick (i+m)) j ∧
      (P t).slot δ ((P t).pick (i+m)) j=n) := by

  apply ((H.after m).between (H.slot δ n)).iff
  intro t i j _ _
  constructor
  · rintro ⟨_,_,_,⟨_,_,rfl⟩,w⟩;exact w
  · rintro ⟨h,v,o⟩
    have a := v.after
    have b := v.live
    have lo : min (i+m) (P t).bound ≤ (P t).pick (i+m) := (search _ _ _).lower
    exact ⟨_,by omega,a,⟨h,by omega,rfl⟩,h,v,o⟩

end Timing

namespace Progression
variable (p : Progression good P δ)
include p

theorem visit (n : Nat) :
    Arc (fun t i j => good t ∧ Alive (P t) i ∧ j<(P t).bound ∧
      (P t).chart.step i n=j) := by
  induction n with
  | zero =>
    apply ((Arc.left p.live).two (Arc.delta 0) And).iff
    intro t i j _ _
    constructor
    · rintro ⟨⟨h,y⟩,e⟩;exact ⟨h,y,e ▸ y.1,e⟩
    · rintro ⟨h,y,_,e⟩;exact ⟨⟨h,y⟩,e⟩
  | succ n ih =>
    apply (ih.between p.successor).iff
    intro t i j _ _
    rw [Chart.step_succ]
    constructor
    · rintro ⟨_,_,_,⟨h,y,_,rfl⟩,_,s,e⟩;exact ⟨h,y,s,e⟩
    · rintro ⟨h,y,s,rfl⟩
      have b := (P t).chart.adv ((P t).chart.step i n)
      have l : i≤(P t).chart.step i n := (P t).chart.order_time (Nat.zero_le _) _
      exact ⟨_,l,Nat.le_of_lt b,⟨h,y,by omega,rfl⟩,h,s,rfl⟩

theorem named (x : Line.Name) :
    Arc (fun t i j => good t ∧ Alive (P t) i ∧ (P t).Names δ i j x) := by
  apply ((p.visit x.count).between (p.report δ x.index)).iff
  intro t i j _ _
  constructor
  · rintro ⟨_,_,_,⟨h,y,_,rfl⟩,_,⟨l,f⟩,b,a,c,o⟩
    exact ⟨h,y,l,f,b,a,c,o⟩
  · rintro ⟨h,y,l,f,b,a,c,o⟩
    have u : i≤(P t).chart.step i x.count := (P t).chart.order_time (Nat.zero_le _) _
    exact ⟨_,u,Nat.le_of_lt b,⟨h,y,by omega,rfl⟩,h,⟨l,f⟩,b,a,c,o⟩

end Progression
end
end GSH.Mixed.Cold
