module

public import GSH.Mix.Placement
public import GSH.Mix.Rows

@[expose] public section

/-!
Concrete finite budgets in §17.4. All calculations use ordinary natural
numbers, including the squared list bound and the copy losses. No part
requires an elementary growth hypothesis.
-/

set_option autoImplicit false
namespace GSH.Mix.Budgets
open GSH.Mix.Mixed GSH.Mix.Distinguish

def large (m : Nat) := 3*m+m*m
def fineVeto (m : Nat) := 100*(m+2)^3
def selected (m : Nat) := 10^4*(m+2)^6
def supply (k k₀ b kQ s₀ Kf : Nat) :=
  10^5*(1+k+k₀+b+kQ)*(1+s₀+Kf)^3

theorem trial_cost (centers : Nat) :
    centers+2*3≤100*(1+centers) := by omega

theorem square (m : Nat) : large m+1≤(m+2)^2 := by
  unfold large
  rw [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_add]
  omega

theorem grow {m : Nat} (p : 1≤m) (n : Nat) : m^n≤m^(n+1) := by
  have h := Nat.mul_le_mul_left (m^n) p
  rw [Nat.pow_succ]
  simpa using h

theorem fine (m : Nat) : 4*large m+2 < fineVeto m := by
  have := square m
  have gs : (m+2)^2≤(m+2)^3 := grow (m:=m+2) (by omega) 2
  unfold fineVeto
  omega

theorem selected_cost (m : Nat) : budget (large m)+1≤selected m := by
  have step := Nat.mul_le_mul (square m) (square m)
  rw [←Nat.pow_add] at step
  have h : large m*(large m-1)≤(m+2)^4 :=
    Nat.le_trans (Nat.mul_le_mul (show large m≤large m+1 by omega)
      (show large m-1≤large m+1 by omega)) step
  have e : (m+2)^4≤(m+2)^5 := grow (m:=m+2) (by omega) 4
  have f : (m+2)^5≤(m+2)^6 := grow (m:=m+2) (by omega) 5
  have b := Nat.le_trans (Nat.div_le_self _ 2) h
  have pos : 0 < (m+2)^4 := Nat.pow_pos (by omega)
  unfold selected budget
  omega

/-- Sum of the extrapolated right losses, both positive estimates,
foreign guards, both abstract projected budgets, and one additional
ten-per-request allowance. This is deliberately redundant. -/
def independent (k₀ b kQ s₀ Kf : Nat) :=
  (k₀+3*b+1)+10+10+2*kQ+2*Kf+10*(1+s₀)

theorem copy_cost (k k₀ b kQ s₀ Kf : Nat) :
    independent k₀ b kQ s₀ Kf + s₀*(4*k₀+1) < supply k k₀ b kQ s₀ Kf := by
  let scale := 1+k+k₀+b+kQ
  let reps := 1+s₀+Kf
  have sp : 1≤scale := by unfold scale;omega
  have rp : 1≤reps := by unfold reps;omega
  have k0 : k₀≤scale := by unfold scale;omega
  have s0 : s₀≤reps := by unfold reps;omega
  have grow3 : reps≤reps^3 := by
    have a := grow rp 1
    rw [Nat.pow_one] at a
    exact Nat.le_trans a (grow rp 2)
  have pos : 1≤scale*reps^3 := Nat.mul_le_mul sp (Nat.le_trans rp grow3)
  have a : scale≤scale*reps^3 := by
    simpa using Nat.mul_le_mul_left scale (Nat.le_trans rp grow3)
  have b1 : reps≤scale*reps^3 := by
    have z := Nat.mul_le_mul sp grow3
    simpa using z
  have st : s₀*k₀≤scale*reps^3 := by
    rw [Nat.mul_comm s₀]
    exact Nat.mul_le_mul k0 (Nat.le_trans s0 grow3)
  change _ < 10^5*scale*reps^3
  rw [Nat.mul_assoc (10^5), Nat.mul_add s₀, Nat.mul_one,
    ←Nat.mul_assoc s₀ 4,Nat.mul_comm s₀ 4,Nat.mul_assoc 4]
  have ub : independent k₀ b kQ s₀ Kf ≤ 50*scale+20*reps := by
    unfold independent scale reps
    omega
  omega

theorem sector_scales (n k : Int) (nn : 0≤n) (kk : 0≤k) :
    let r₀ := 105
    let sep := 100*(k+r₀+1)
    let δ := 100*(n+sep+10)
    let r₁ := 1000*(n+sep+1000)
    let r₂ := 10*r₁
    10*k+100≤sep ∧ 200≤sep ∧ 100*(n+r₀+10)≤δ ∧
    200+7*n+7≤r₁ ∧ 2*(200+7*n+7)+r₁≤r₂ := by
  dsimp
  omega

theorem fixed_sites {g : Int} (pg : 0<g) :
    let J := 10^6
    let R := J*g
    let Δ := 10^15*R
    61*g+g≤R/100 ∧ R<Δ ∧ (301*Δ+g-1)/g = 301*10^15*J := by
  dsimp
  refine ⟨by omega,by omega,?_⟩
  apply Int.le_antisymm
  · rw [Int.ediv_le_iff_le_mul pg]
    omega
  · rw [Int.le_ediv_iff_mul_le pg]
    omega

end GSH.Mix.Budgets
