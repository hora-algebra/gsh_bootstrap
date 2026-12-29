module

public import GSH.Orbit.Late
public import GSH.PowerTrials.Packed

@[expose] public section

/-!
Compatibility of the microscopic placement parameters with
the independently constructed angular assembly.
-/
set_option autoImplicit false
namespace GSH.Pilot
open Orbit Pinning Pinning.Assembly Physical Stages High
open Mix.Residues
variable {A E : Type} {n k : Nat} {τ : Int} {P : Config E n τ}
    {B : Assembly P A k} {L : Lamp A} {a : Factors L}
    {u : Orbit.Demand a} {f g : Line A}
    {z x y d q p t₀ m₀ : Int} {j : P.J} {b : P.B}


structure Tune (P : Config E n τ) (a : Factors L) : Prop where
  weight : (P.m:Int)=L.m*L.b
  narrow : P.Y.N+3*L.b+2≤L.B
  reading : P.Y.N≤L.k
  early : Coprime P.Y.N (a.F*a.P)
  size : a.F*a.P≤(P.d:Int)
  factor : a.F*a.P∣(P.d:Int)
  token : 1000*(L.m*L.b)+3*L.b+2≤L.B
  room : a.total≤P.D ∧ 1000*(L.m*L.b)≤P.D
  cutoff : P.Q₀=L.Q
  phase : a.total∣P.Φ
  later : a.total∣P.σ

namespace Tune
variable (h : Tune P a)

include h in
theorem stride : a.F*a.P∣P.D :=
  Int.dvd_trans h.factor (Int.dvd_mul_left ..)

include h in
theorem pin (p r : Int) :
    ∃ o : Fin P.d, ∀ t : Int, (p+(P.D*t+P.Y.N*o.val))%(a.F*a.P)=r%(a.F*a.P) := by
  obtain ⟨x,e⟩ := h.early.scale (r-p)
  let v := x%(a.F*a.P)
  have big := Int.mul_pos a.f₀ a.p₀
  have lo : 0≤v := Int.emod_nonneg _ (Int.ne_of_gt big)
  have hi : v<(P.d:Int) := Int.lt_of_lt_of_le (Int.emod_lt_of_pos _ big) h.size
  let o : Fin P.d := ⟨v.toNat,by omega⟩
  have val : (o.val:Int)=v := Int.toNat_of_nonneg lo
  have y : (P.Y.N*o.val)%(a.F*a.P)=(r-p)%(a.F*a.P) :=
    (congr_mul rfl (val ▸ Int.emod_emod ..)).trans e
  refine ⟨o,?_⟩
  intro t
  have a' : (P.D*t+P.Y.N*o.val)%(a.F*a.P)=(r-p)%(a.F*a.P) := by
    rw [Int.add_emod,Int.emod_eq_zero_of_dvd (Int.dvd_trans h.stride (Int.dvd_mul_right _ t)),
      Int.zero_add,Int.emod_emod,y]
  rw [Int.add_emod,a',←Int.add_emod,show p+(r-p)=r by omega]

end Tune
end GSH.Pilot
