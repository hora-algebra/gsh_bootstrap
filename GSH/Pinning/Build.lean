module

public import GSH.Pinning.Region

@[expose] public section

/-!
Instantiation after the fine stage. The joint phase modulus
includes every prescribed small-period exponent. The ordinary
physical tier exponent includes the further common multiplier.
Neither number is part of the fine label alphabet.
-/
set_option autoImplicit false
namespace GSH.Pinning
open Scaled Physical Stages FineSignal Coarse
variable {E A J B C : Type} {n k m K : Nat} {τ : Int}

noncomputable def joint (τ F Q : Int) := F*Ordinary.fact Q.toNat*τ

theorem joint_pos {F Q : Int} (tp : 0<τ) (fp : 0<F) : 0<joint τ F Q :=
  Int.mul_pos (Int.mul_pos fp (Ordinary.fact_pos _)) tp

theorem joint_dvd {F Q q : Int} (qp : 0<q) (le : q≤Q) : q*τ∣joint τ F Q :=
  Int.mul_dvd_mul_right _ (Int.dvd_trans (Ordinary.fact_div _ qp (by omega))
    (Int.dvd_mul_left ..))

theorem extra_div (τ F Q : Int) : F∣joint τ F Q :=
  Int.dvd_trans (Int.dvd_mul_right ..) (Int.dvd_mul_right ..)

structure Plan (E : Type) (n : Nat) (τ : Int) where
  tp : 0<τ
  d : Nat
  dp : 0<d
  cutoff : Int
  multiplier : Int
  fp : 0<multiplier
  pad : Int
  pp : 0<pad
  radius : Int
  wide : 110≤radius/3
  fix : Nat
  copies : Nat
  J : Type
  B : Type
  C : Type
  project : E → J
  guards : Policy n J B C
  env : Listed E
  param : Listed B
  aux : Listed C

noncomputable def Plan.config (D : Plan E n τ) (h : Base E n K m) : Config E n τ where
  K := K
  m := m
  H := h
  d := D.d
  dp := D.dp
  Q₀ := D.cutoff
  Φ := joint τ D.multiplier D.cutoff
  fp := joint_pos D.tp D.fp
  phases := fun _ => joint_dvd
  σ := τ*D.multiplier
  sp := Int.mul_pos D.tp D.fp
  tp := D.tp
  exp := Int.dvd_mul_right ..
  pad := D.pad
  pp := D.pp
  δ := D.radius
  wide := D.wide
  fix := D.fix
  copies := D.copies
  J := D.J
  B := D.B
  C := D.C
  before := D.project
  policy := D.guards
  env := D.env
  listedB := D.param
  listedC := D.aux

/-- Every later plan can use the same fine alphabet and order. -/
theorem construction (ha : Listed A) (he : Listed E) (n k K : Nat) (pm : 0<m) :
    ∃ H : Base E n K m, ∀ (τ : Int) (D : Plan E n τ),
      Nonempty (Assembly (D.config H) A k) := by
  obtain ⟨H⟩ := base he n K _ pm
  exact ⟨H,fun _ D => assemble (D.config H) ha k⟩

end GSH.Pinning

