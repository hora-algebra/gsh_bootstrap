module

public import GSH.Mixed.VCount

@[expose] public section

/-! Bounds and terminal status at arbitrary interruption sites.
The countdown to the reference site and the original posting cap
are updated separately. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall PacketSpec
open scoped Classical
noncomputable section
variable {α M V D : Type} {d g δ r i j k q m n N : Nat}
    {P Q : Line} {p : Param}
    {w v : Journal α M D d}


namespace Dossier
open GSH.Pay (Goal)
variable {a e z u : Nat} {mand : Mandate p M V} {goal : Goal}
    {π : LowPlan p M V} {action : HAction p M V}


structure Payable (mand : Mandate p M V) (e : Nat) : Prop where
  orbit : ∀ n, mand.aim.target=.orbit n → e<n
  general : safeGeneral p.L.k (subtract e mand.aim.target)
  low : ∀ π u goal, mand=.low π u goal → u+e<p.L.d

theorem Payable.compatible (h : Payable mand e) :
    Together mand (reduced e mand) := by
  apply reduced_together
  rintro u plan n rfl
  exact Nat.le_of_lt (h.orbit _ rfl)

theorem Payable.explicit (h : Payable (.high action goal) e)
    (orig : HName p) (eq : orig.goal=goal) :
    ∃ fresh : HName p, fresh.goal=subtract e goal ∧ fresh.goal.explicitOK p.L := by
  subst goal
  let new : HName p := ⟨⟨orig.count.val-e,by have := orig.count.isLt;omega⟩,orig.rank⟩
  have same : new.goal=subtract e orig.goal := by
    simp only [HName.goal,new];cases orig.rank <;> rfl
  have size := orig.count.isLt
  refine ⟨new,same,?_⟩
  rw [same]
  have ok := h.general
  have ord := h.orbit
  simp only [Mandate.aim,HName.goal] at *
  cases hr : orig.rank with
  | none =>
    rw [hr] at ord
    exact decide_eq_true (show 0<orig.count.val-e ∧ orig.count.val-e≤30*p.L.H from by
      have := ord _ rfl;omega)
  | some r =>
    rw [hr] at ok
    exact decide_eq_true (show p.L.k≤orig.count.val-e ∧ orig.count.val-e≤30*p.L.H ∧
      0<r.val+1 from ⟨ok _ _ rfl,by omega,by omega⟩)

theorem Payable.adjust (h : Payable (.low π u goal) e)
    (orig : (u=0 ∧ π.goal=goal) ∨ π.goal.adjust p.L u=some goal) :
    π.goal.adjust p.L (u+e)=some (subtract e goal) := by
  have room := h.low _ _ _ rfl
  have ord : ∀ n, goal=.orbit n → e<n := h.orbit
  have gen : safeGeneral p.L.k (subtract e goal) := h.general
  rcases orig with ⟨rfl,rfl⟩|old
  · unfold LowPlan.goal at ord gen ⊢
    generalize ht : π.target=target at ord gen ⊢
    cases target with
    | none => exact Pay.age_terminal.mpr room
    | some n =>
      have bound := n.count.isLt
      change (∀ i,n.goal=.orbit i → e<i) at ord
      change safeGeneral p.L.k (subtract e n.goal) at gen
      change n.goal.adjust p.L _=some (subtract e n.goal)
      unfold VName.goal at ord gen ⊢
      generalize hr : n.rank=rank at ord gen ⊢
      cases rank with
      | none =>
        have lt := ord _ rfl
        rw [Goal.adjust,ite_eq_left (by omega),Nat.zero_add]
        rfl
      | some r =>
        have safe : p.L.k≤n.count.val-e := gen _ _ rfl
        have pos := p.L.reserve
        rw [Goal.adjust,ite_eq_left (by omega),Nat.zero_add]
        rfl
  generalize ht : π.goal=b at old ⊢
  cases b with
  | terminal =>
    simp [Goal.adjust] at old
    obtain ⟨_,rfl⟩ := old
    exact Pay.age_terminal.mpr room
  | orbit n =>
    simp only [Goal.adjust] at old
    split at old
    · next first =>
      cases old
      have := ord _ rfl
      rw [Goal.adjust,ite_eq_left (by omega),Nat.sub_add_eq]
      rfl
    contradiction
  | general n r =>
    simp only [Goal.adjust] at old
    split at old
    · next first =>
      cases old
      have safe : p.L.k≤n-u-e := gen _ _ rfl
      have pos := p.L.reserve
      rw [Goal.adjust,ite_eq_left (by omega),Nat.sub_add_eq]
      rfl
    contradiction

end Dossier
end
end GSH.Mixed.Cold

