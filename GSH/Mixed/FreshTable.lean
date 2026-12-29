module

public import GSH.Mixed.CommonFuture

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

variable {a c z : PortRef α M V D₀ b Aux g.d}
    {o : Ticket p M V} {d₁ : Bid p M V}

variable {l l' r' q' i' j' : Nat}


theorem span_pos (ok : Almanac.permitted L (S.script t))
    (le : S.first<S.position t j) : 0<S.span F t j := by
  rw [span,capElapsed,ite_eq_left ok]
  exact Nat.le_min.mpr ⟨Nat.lt_trans p.L.age p.L.window,elapsed_pos le⟩

theorem single_step_table
    (ok : Almanac.permitted L (S.script t)) (le : S.first<S.position t j)
    (gen : z₀.aim.general) :
    (S.advance F t j z₀).table=
      Pay.Tape.cut 1 (F.newer ((S.advance F t j z₀).script (t.drop j)) (S.position t j)) := by
  have g : S.aperture F t j z₀=Pay.Tape.cut 1 (F.newer (S.script t) (S.position t j)) := by
    funext k
    rw [aperture,general_width _ gen,Pay.Tape.cut,Pay.Tape.cut]
    split
    · next lo =>
      rw [uncut,Pay.Tape.advance,ite_eq_left (by have := span_pos (F:=F) ok le;omega)]
    rfl
  have e := advance_full (S:=S) (F:=F) (t:=t) (j:=j) (z₀:=z₀)
  have new : Almanac.permitted L ((S.advance F t j z₀).script (t.drop j)) := by
    rw [Almanac.permitted,e];exact ok

  have cut (s₀ : Option (Pay.Owner (Content p M V))) (y : Pay.Tape (Content p M V)) :
      carry (Pay.Tape.cut 1 y) s₀=Pay.Tape.cut 1 y := by
    funext k
    cases s₀ with
    | none => simp only [carry,Pay.Tape.cut];split <;> rfl
    | some c =>
      cases c with
      | h => rfl
      | v a m x =>
        simp only [carry,Pay.Tape.cut]
        split <;> first | rfl | split <;> first | rfl | omega
  rw [installed_table,g,cut]
  funext k
  rw [Pay.Tape.cut,Pay.Tape.cut]
  split
  · next lo =>
    obtain rfl : k=0 := by omega
    have pos : 0<p.L.d := Nat.lt_trans p.L.age p.L.window
    rw [Almanac.newer_visit new (Nat.le_refl _) (Or.inl ⟨rfl,rfl⟩) pos,e,
      Almanac.newer_visit ok (Nat.le_refl _) (Or.inl ⟨rfl,rfl⟩) pos]
  rfl


end Dossier
end
end GSH.Mixed.Cold

