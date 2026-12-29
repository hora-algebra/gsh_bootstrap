module

public import GSH.Mixed.Lookup

@[expose] public section

/-!
Choice of the common late multiple after the early deterministic
readings. No low tape size enters the bound. The auxiliary cycle
for the monoid may be chosen first, independently of the letters,
the high widths and the deterministic control.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Avoider

variable {α M V S : Type} {g : RawScale} {R : Raw α g}

theorem power_prod (T : Action α M V) (u : Word α) (n : Nat) :
    T.prod (power u n)=advance (fun x => T.mul x (T.prod u)) n T.unit := by
  induction n with
  | zero => exact T.nil
  | succ n ih => rw [power,T.append,ih]; rfl

theorem stable (T : Action α M V) (K : Geom.Control R) (C : Cycle M)
    (mature : C.start≤K.τ₀) (step : C.step ∣ g.period) : Geom.Stable T K := by
  intro u m z large multiple
  have eq : (z+m)%C.step=m%C.step := by
    obtain ⟨k,rfl⟩ := Nat.dvd_trans step multiple
    rw [Nat.add_comm,Nat.add_mul_mod_self_left]
  rw [power_prod,power_prod,C.same _ (by omega) (by omega : C.start≤m) (Nat.dvd_refl _) eq]

structure Budget (C : Cycle S) (d τ keep : Nat) where
  cut : Nat
  m : Nat
  spread : 30*d+τ ≤ cut
  before : C.start + 6*d ≤ cut
  short : cut<m
  trans : C.step ∣ m
  prior : keep ∣ m

namespace Budget

theorem exists_of (C : Cycle S) (d τ : Nat) {keep : Nat} (pos : 0<keep)
    (lower : Nat) : ∃ B : Budget C d τ keep, lower<B.m := by
  let cut := 30*d+τ+C.start+6*d+lower
  let mul := keep*C.step
  let m := (cut+1)*mul
  have hi : cut<m :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos pos C.positive)
  have dvd : mul ∣ m := Nat.dvd_mul_left _ _
  exact ⟨⟨cut,m,by unfold cut;omega,by unfold cut;omega,hi,
    Nat.dvd_trans (Nat.dvd_mul_left _ _) dvd,Nat.dvd_trans (Nat.dvd_mul_right _ _) dvd⟩,
    Nat.lt_of_le_of_lt (by unfold cut;omega) hi⟩

noncomputable section
variable {C : Cycle S} {keep : Nat} {K : Geom.Control R}

def meter (B : Budget C g.d K.τ₀ keep) (small : B.m≤g.base) (div : B.m∣g.period) :
    Meter K := ⟨B.m,B.cut,B.spread,B.short,small,div⟩

end
end Budget

/-- This calibration is available before any assignment is in
the alphabet. It holds for the entire underlying monoid. -/
theorem calibrate (hm : Listed M) :
    ∃ τ : Nat, 0<τ ∧
      ∀ {α V : Type} {g : RawScale} {R : Raw α g} (T : Action α M V) (K : Geom.Control R),
        τ≤K.τ₀ → τ ∣ g.period → Geom.Stable T K := by
  obtain ⟨C⟩ := Cycle.exists_of hm
  let τ := C.step*(C.start+1)
  have grow : C.start<τ := Nat.le_mul_of_pos_left _ C.positive
  refine ⟨τ,by omega,?_⟩
  intro α V g R T K size step
  exact stable T K C (by omega) (Nat.dvd_trans (Nat.dvd_mul_right _ _) step)

end GSH.Mixed.Cold
