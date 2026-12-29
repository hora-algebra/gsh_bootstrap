module

public import GSH.Mixed.Geom.LedgerChoice
public import GSH.Dispatch.Plans

@[expose] public section

set_option autoImplicit false
namespace GSH.Fixture
open GSH.Mixed GSH.Mixed.PacketSpec GSH.Mixed.Cold GSH.Mixed.Cold.Dossier
open LedgerBounds

theorem ledger_bounds_at (h : Nat) (large : 10^6≤h) :
    ∃ L : GSH.Pay.Limits, ∃ hist B Θ : Nat, ∃ scales : GSH.Control.Scales, ∃ η : Nat,
    0<B ∧ ∀ p : Param, p.L=L → p.hist=hist → p.B=B →
      LedgerBounds p h Θ ∧ Bounds p scales Θ η :=
  ⟨limits h,archive h,cards h,clearance h,schedule (clearance h),1,
    Nat.zero_lt_succ _,fun p x y z => ⟨build large p x y z,thinning h x⟩⟩

theorem ledger_bounds :
    ∃ L : GSH.Pay.Limits, ∃ hist B h Θ : Nat, ∃ scales : GSH.Control.Scales, ∃ η : Nat,
    0<B ∧ ∀ p : Param, p.L=L → p.hist=hist → p.B=B →
      LedgerBounds p h Θ ∧ Bounds p scales Θ η := by
  obtain ⟨L,hist,B,Θ,s₀,η,all⟩ := ledger_bounds_at (10^6) (Nat.le_refl _)
  exact ⟨L,hist,B,10^6,Θ,s₀,η,all⟩

open GSH.Avoider

theorem ledger_basis {A M V : Type} (ha : Listed A) (hm : Listed M) (hv : Listed V)
    (T : Action A M V) (laws : Laws T) :
    ∃ j : Dispatch.Basis T, ∃ h Θ : Nat, ∃ s₀ : GSH.Control.Scales, ∃ η : Nat,
      LedgerBounds j.p h Θ ∧ Bounds j.p s₀ Θ η := by
  obtain ⟨L,hist,B,h,Θ,s₀,η,pos,all⟩ := ledger_bounds
  obtain ⟨j,x,y,z⟩ := Dispatch.basis ha hm hv T laws B pos L hist
  exact ⟨j,h,Θ,s₀,η,all j.p x y z⟩

end GSH.Fixture
