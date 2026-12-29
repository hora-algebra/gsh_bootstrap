module

public import GSH.Mixed.Revealed
public import GSH.Mixed.Geom.Inward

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


theorem Pending.further (ok : Almanac.permitted L w) (h : Pending w r)
    (early : r≤i) (seen : Attend (F.changed w) i) (live : q<(F.line (erase w)).bound)
    (long : (F.line (erase w)).clock s.δ i+100*((k+1)*s.δ)<
      (F.line (erase w)).clock s.δ q) :
    block (F.changed w) i+k<block (F.changed w) q := by
  let P := F.line (erase w)
  have before : (F.line (erase w)).chart.step i (k+1)<q := by
    have c := (F.measured _ ok).interval_high (n:=k+1)
      (show i<(F.line (erase w)).bound from seen.1)
    have less : min ((F.line (erase w)).chart.step i (k+1)) (F.line (erase w)).bound<q :=
      Nat.lt_of_not_ge fun bad => Nat.not_le_of_gt long
        (Nat.le_trans ((F.line (erase w)).ordered s.δ bad) c)
    omega
  have eq : (F.changed w).chart.step i (k+1)=P.chart.step i (k+1) := (h.after P).orbit early _
  rw [←show _=P.chart.step i (k+1) from eq] at before
  obtain ⟨l,j,e⟩ := seen
  unfold block
  rw [(F.changed w).visit e l, Nat.add_assoc j 1 k,Nat.add_comm 1 k]
  apply (F.changed w).lt_label.mpr
  rw [Chart.step_add,e]

  exact ⟨Nat.le_of_lt before,Nat.lt_trans before live⟩
end
end GSH.Mixed.Cold
