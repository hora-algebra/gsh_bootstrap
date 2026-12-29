module

public import GSH.Setup.Before

@[expose] public section

/-!
Construction of the actual angular station with a prescribed
policy. The policy and all the remaining numerical budgets
may use the complete earlier structure, including its periods.
-/
set_option autoImplicit false
namespace GSH.Setup
open Mixed Mixed.PacketSpec Dispatch Pinning Pilot Orbit Tuning
open scoped Classical
noncomputable section
variable {A M V X E J B C : Type} {T : Avoider.Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {P : Config E K.n K.τ}
variable {h : Nat}

structure After (R : Before K D J h) where
  B : Type
  C : Type
  guards : Policy K.n J B C
  param : Listed B
  aux : Listed C
  pad : Int
  tolerance : Int
  table : Nat
  losses : Nat

namespace After
variable {R : Before K D J h} (q : After R)

def baseLoss (R : Before K D J h) :=
  (R.lamp.k+3*R.lamp.b+1).toNat

def plan : Plan (Bundle K J) K.n K.τ where
  tp := Mix.Phases.prod_pos _
  d := R.d
  dp := R.width.pos
  cutoff := R.cutoff
  multiplier := R.factors.total
  fp := R.factors.big
  pad := max R.cutoff q.pad
  pp := Int.lt_of_lt_of_le R.large (Int.le_max_left ..)
  radius := max 330 q.tolerance
  wide := by omega
  fix := q.table*q.table
  copies := max q.losses (baseLoss R) + reserve n R.lamp.k + 1
  J := J
  B := q.B
  C := q.C
  project := Prod.fst
  guards := q.guards
  env := PowerTrials.listed K R.letters
  param := q.param
  aux := q.aux

abbrev config := q.plan.config R.Y
abbrev TypeOf := Station K q.config

theorem consistent : Tune q.config R.factors :=
  Tuning.compatible R.Y R.early R.marks R.pair q.plan R.size
    R.width R.gap.1 (Int.dvd_refl _)

theorem room : q.losses+reserve n R.lamp.k<q.config.copies ∧
    baseLoss R+reserve n R.lamp.k<q.config.copies := by
  change _<max q.losses (baseLoss R) + reserve n R.lamp.k + 1 ∧ _<max q.losses (baseLoss R) + reserve n R.lamp.k + 1
  omega

theorem display : q.table*q.table≤q.config.fix := Nat.le_refl _

theorem early : R.lamp.Q≤q.config.pad := Int.le_max_left ..
theorem pad_le : q.pad≤q.config.pad := Int.le_max_right ..
theorem avoid : q.tolerance≤q.config.δ := Int.le_max_right ..

def spare (K : Service T p) : K.Front :=
  ⟨fun _ => (T.unit,false),fun _ => False,(T.unit,false)⟩

theorem make (f : J → Call p M V) :
    ∃ S : q.TypeOf, S.name=f ∧ S.X.get=Prod.fst ∘ Prod.snd ∧
      S.X.details=Prod.snd ∘ Prod.snd ∧ S.F.D=R.stride := by
  obtain ⟨b⟩ := assemble q.config (show Listed A from ⟨_,K.enum⟩) K.k
  exact ⟨⟨PowerTrials.pack K q.config (J:=J) id (fun _ _ _ => rfl) (spare K),b,f⟩,
    rfl,rfl,rfl,rfl⟩

end After
end
end GSH.Setup
