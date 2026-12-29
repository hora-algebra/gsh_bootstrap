module

public import GSH.Mixed.Damage

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Incidence GSH.Mixed.PacketSpec
variable {p : Param} {U : GSH.Beacon.Tables p} {n b : Nat}
  {D₀ : GSH.Beacon.Ports U n} {Aux : Type}
  {T : Action α M V} {R : Raw α g} {C : Code α M}
  {F : Almanac T R s C L (Record D₀ M V b Aux)}
  {w v : Journal α M (Record D₀ M V b Aux) g.d}
  {i j k q r m : Nat}

open Journal Hot
variable {t t' x y : Incidence.Program α M V D₀ b Aux g.d}

variable {J : Dispatching F} {E : Ledger F} {A : AuditCap α M (Record D₀ M V b Aux) g.d}
    {u : Start p M V} {d₀ : Bid p M V}
variable {B : Stored p M V} {r₀ : Claim p M V A}
    {X : Type} {phi : AnswerKey p M V A → Incidence.Program α M V D₀ b Aux g.d →
      Incidence.Program α M V D₀ b Aux g.d → X}

variable {S S₁ S₂ : RegisterState α M V D₀ b Aux g.d} {z₀ : Mandate p M V}

namespace Dossier

open GSH.Control
variable {Θ η : Nat}


variable {v₁ : Journal α M (Record D₀ M V b Aux) g.d} {u₁ u₂ i₁ i₂ q₁ q₂ : Nat}

theorem Damage.reserve (a : Damage J E v Θ η u₁ S w t q i)
    (k : Reserves J) : block (F.changed v) S.first + p.L.k ≤ u₁+Θ := by
  have h := a.hazard.early a.phase.reached k
  rw [poll_start] at h
  have m := E.steady S.past t (Nat.zero_le (i-1))
  have := a.begin
  omega

theorem Damage.same_turn (fin : F.Final) (hv : Listed V) (k : Reserves J)
    (a : Damage J E v Θ η u₁ S w t q i)
    (z : Damage J E v Θ η u₂ S₁ v₁ t' q₁ i₁)
    (left : u₁+Θ<u₂+p.L.k) (right : u₂+Θ<u₁+p.L.k) :
    S=S₁ ∧ t=t' := by
  by_cases order : S.first≤S₁.first
  · have later : S₁.first<S.position t q := by
      apply Nat.lt_of_not_ge
      intro h
      have e : block (F.changed v) (S.position t q)≤block (F.changed v) S₁.first :=
        Line.label_mono _ h
      rw [a.time] at e
      have := z.reserve k
      omega
    exact a.phase.reached.no_gap fin hv z.phase.reached (a.phase.text.symm.trans z.phase.text)
      order later a.quiet

  have later : S.first<S₁.position t' q₁ := by
    apply Nat.lt_of_not_ge
    intro h
    have e : block (F.changed v) (S₁.position t' q₁)≤block (F.changed v) S.first :=
      Line.label_mono _ h
    rw [z.time] at e
    have := a.reserve k
    omega
  obtain ⟨p,l⟩ := z.phase.reached.no_gap fin hv a.phase.reached (z.phase.text.symm.trans a.phase.text)
    (Nat.le_of_not_ge order) later z.quiet
  exact ⟨p.symm,l.symm⟩

theorem Event.tight (fin : F.Final) (hv : Listed V) (k : Reserves J)
    (a : Event J E v Θ η u₁) (z : Event J E v Θ η u₂)
    (left : u₁+Θ+η+1<u₂+p.L.k) (right : u₂+Θ+η+1<u₁+p.L.k) :
    u₁≤u₂+Θ+401 := by
  obtain ⟨S,w,t,q,i,a⟩ := a
  obtain ⟨S₁,v₁,t',q₁,i₁,z⟩ := z
  obtain ⟨rfl,rfl⟩ := a.same_turn fin hv k z (by omega) (by omega)
  have x := a.begin
  have y := a.limit
  have e := z.begin
  have f := z.limit
  have d := a.hazard.tight a.phase.reached k z.hazard (by omega) (by omega)
  omega


end Dossier
end
end GSH.Mixed.Cold

