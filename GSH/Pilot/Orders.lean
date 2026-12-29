module

public import GSH.Pilot.Registry

@[expose] public section

/-!
A single stronger joint modulus is sufficient for all shifted
phases and cuts. Choose it after the large period bound and
independently of the low clock. The exceptional tile spacing
parameter can be bounded below by any preassigned integer.
-/
set_option autoImplicit false
namespace GSH.Pilot
open Orbit Pinning Pinning.Assembly Physical Stages High
open Mix.Residues
variable {A E : Type} {n k : Nat} {τ : Int} {P : Config E n τ}
    {B : Assembly P A k} {L : Lamp A} {a : Factors L}
    {u : Orbit.Demand a} {f g : Line A}
    {z x y d q p t₀ m₀ : Int} {j : P.J} {b : P.B}

variable {I : Type} {U S W : Int}

structure Common (a : Factors L) (d τ U : Int) : Prop where
  positive : 0<U
  small : a.total∣U
  all : ∀ q, 0<q → q≤d → q*τ∣U

theorem common (a : Factors L) (d : Int) (pos : 0<τ) :
    ∃ U, Common a d τ U :=
  ⟨joint τ a.total d,joint_pos pos a.big,extra_div ..,fun _ => joint_dvd⟩

theorem step_size (N : Int) (np : 0<N) (p : 0<U) (limit : Int) :
    ∃ h, limit<h ∧ 0<h ∧ limit<h*N+1 ∧ 0<h*N+1 ∧ (h*N+1)%U=1%U := by
  let w := max limit 0 + 2
  have u : 1≤w := by unfold w;omega
  have v : limit<w := by unfold w;omega
  have first := Int.mul_le_mul_of_nonneg_left (show 1≤U by omega) (show 0≤w by omega)
  rw [Int.mul_one] at first
  have second := Int.mul_le_mul_of_nonneg_left (show 1≤N by omega) (show 0≤w*U by omega)
  rw [Int.mul_one] at second
  refine ⟨w*U,by omega,by omega,by omega,by omega,?_⟩
  rw [show w*U*N+1=1+w*N*U by grind,Int.add_mul_emod_self_right]

structure Basis (R : Registry I U B.F.N) (S W : Int) : Prop where
  sp : 0<S
  single : S%U=1%U
  wp : 0<W
  factor : S*R.width*U∣W

theorem basis (R : Registry I U B.F.N) (h : Common a d τ U)
    (pd : 0<d) (ps : 0<S) (single : S%U=1%U) :
    ∃ W, Basis R S W ∧ τ∣W := by
  have : τ∣U := by
    have := h.all 1 (by decide) pd
    rwa [Int.one_mul] at this
  exact ⟨S*R.width*U,⟨ps,single,Int.mul_pos (Int.mul_pos ps R.positive) h.positive,
    Int.dvd_refl _⟩,Int.dvd_trans this (Int.dvd_mul_left ..)⟩

end GSH.Pilot
