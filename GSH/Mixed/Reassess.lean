module

public import GSH.Mixed.Retrace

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

variable {a c z : PortRef α M V D₀ b Aux g.d}


namespace CommonSite
variable (h : CommonSite F r w v q)
include h
theorem batch_observed (atQ : Attend (F.changed w) q) {d : Beacon.Past p}
    (b : Archive.batch E w r q i d) : Archive.batch E v r q i d := by
  obtain ⟨m,lo,lt,k,g⟩ := b
  refine ⟨m,lo,lt,?_,?_⟩
  · rwa [←h.same_block (Nat.le_of_lt lt),←h.same_block (Nat.le_refl _)]
  rcases g with ⟨s,g⟩|⟨a,u,l,z⟩
  · have early : block (F.changed w) m<block (F.changed w) q := by
      obtain ⟨yes,_,e⟩ := atQ
      exact (F.changed w).before_visit e yes lt
    exact .inl ⟨(h.same_visit (Nat.le_of_lt lt)).mp s,g.trans (E.voice.fixed h lo s early).1⟩
  exact .inr ⟨a,u.from_past h.same (l ▸ lt),l,z⟩

theorem batch_equal (atQ : Attend (F.changed w) q) (E : Ledger F) :
    Archive.batch E w r q=Archive.batch E v r q := by
  funext i d
  exact propext ⟨h.batch_observed atQ,h.symm.batch_observed ((h.same_visit
    (Nat.le_refl _)).mp atQ)⟩

theorem capture_again (atQ : Attend (F.changed w) q) (less : r≤q)
    {old new : Replacement p} (e : Archive.Captured E old w r q new) :
    Archive.Captured E old v r q new := by
  unfold Archive.Captured
  rw [←h.batch_equal atQ,←h.same_block less,←h.same_block (Nat.le_refl _)]
  exact e

theorem through_visit (atI : Attend (F.changed w) i) (before : i≤q) :
    CommonSite F r w v i :=
  ⟨h.first,h.second,h.same.shorter before,fun _ k => h.tags _ (Nat.le_trans k before),
    atI.alive,Nat.lt_of_le_of_lt before h.later,h.pending,h.following⟩
end CommonSite
end
end GSH.Mixed.Cold
