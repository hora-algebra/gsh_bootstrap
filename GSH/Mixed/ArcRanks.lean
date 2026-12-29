module

public import GSH.Mixed.Timing

@[expose] public section

/-!
Only bounded rank tests are required. Earlier sites at
strictly lower coordinates have strictly smaller cost, even
when much of the intervening interval costs zero.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section

variable {α M D : Type} {d : Nat}
variable {P : Line} {i j k n δ : Nat}

theorem lower_clock (live : i<P.bound) (seen : P.site i) (lt : i<j) :
    P.clock δ i<P.clock δ j := by
  have u := P.ordered δ lt
  rw [Line.clock_succ,P.tick_one δ (Nat.le_refl _) live seen (by omega)] at u
  exact u

theorem earlier_rank (live : i≤P.bound) (early : j≤i) :
    P.rank δ (P.clock δ i+k) j=0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e : ¬ (P.site j=true ∧ P.clock δ i+k ≤ P.clock δ j) := by
      rintro ⟨f,h⟩
      have := lower_clock (δ:=δ) (show j<P.bound by omega) f early
      omega
    rw [Line.rank_succ,ih (by omega),ite_eq_right e]

theorem prior_site (live : j≤P.bound) (threshold : Nat)
    (n : Nat) (enough : n<P.rank δ threshold j) :
    ∃ m, m<j ∧ Alive P m ∧ threshold≤P.clock δ m ∧ n≤P.rank δ threshold m := by
  induction j with
  | zero => simp [Line.rank] at enough
  | succ j ih =>
    by_cases h : n<P.rank δ threshold j
    · obtain ⟨m,l,y⟩ := ih (by omega) h
      exact ⟨m,by omega,y⟩
    rw [Line.rank_succ] at enough
    split at enough
    next ok => exact ⟨j,by omega,⟨live,ok.1⟩,ok.2,by omega⟩
    next => omega

theorem rank_step (le : i≤j) (live : j≤P.bound) :
    n+1 ≤ P.rank δ (P.clock δ i+k) j ↔
    ∃ m, i≤m ∧ m<j ∧ Alive P m ∧ P.clock δ i+k≤P.clock δ m ∧
      n≤P.rank δ (P.clock δ i+k) m := by
  constructor
  · intro h
    obtain ⟨m,u,p,v,r⟩ := prior_site live _ _ h
    have ok : i≤m := by
      by_cases t : m<i
      · have e := lower_clock (δ:=δ) (Nat.lt_of_lt_of_le t (Nat.le_trans le live)) p.2 t
        omega
      omega
    exact ⟨m,ok,u,p,v,r⟩
  · rintro ⟨m,_,l,u,p,b⟩
    exact Nat.lt_of_le_of_lt b (P.rank_strict δ l u.2 p)

namespace Timing
variable {good : Tape α M D d → Prop} {P : Tape α M D d → Line}
variable (H : Timing good P) (δ k : Nat)
include H

theorem rank (n : Nat) :
    Arc (fun t i j => (good t ∧ Alive (P t) j) ∧
      n≤(P t).rank δ ((P t).clock δ i+k) j) := by
  induction n with
  | zero => exact (Arc.right H.live).iff (fun _ _ _ _ _ => by simp)
  | succ n ih =>
    have event := (ih.two (H.coverage δ k) And).between Arc.positive
    apply ((Arc.right H.live).two event And).iff
    intro t i j le _
    constructor
    · rintro ⟨h,m,a,_,⟨⟨⟨_,x⟩,y⟩,_,z⟩,e⟩
      exact ⟨h,(rank_step le (Nat.le_of_lt h.2.1)).mpr ⟨m,a,e,x,z,y⟩⟩

    · rintro ⟨h,p⟩
      obtain ⟨m,a,b,x,y,z⟩ := (rank_step le (Nat.le_of_lt h.2.1)).mp p
      exact ⟨h,m,a,Nat.le_of_lt b,⟨⟨⟨h.1,x⟩,z⟩,h.1,y⟩,b⟩

theorem ordinal (n : Nat) :
    Arc (fun t i j => (good t ∧ Alive (P t) j) ∧
      n=(P t).rank δ ((P t).clock δ i+k) j+1) := by
  apply ((H.rank δ k (n-1)).two (H.rank δ k n) (fun a b => a ∧ ¬b)).iff
  intro t i j _ _
  by_cases h : good t ∧ Alive (P t) j
  · simp only [h,true_and]; omega
  simp only [h,false_and]

theorem slot (n : Nat) :
    Arc (fun t i j => good t ∧ (P t).Visible δ i j ∧ (P t).slot δ i j=n) := by
  apply ((H.visible δ).two (H.ordinal δ 0 n) And).iff
  intro t i j _ _
  constructor
  · rintro ⟨⟨h,p⟩,_,o⟩; exact ⟨h,p,o.symm⟩
  · rintro ⟨h,p,o⟩; exact ⟨⟨h,p⟩,⟨h,p.live,p.valid⟩,o.symm⟩

end Timing
end
end GSH.Mixed.Cold
