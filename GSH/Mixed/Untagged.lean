module

public import GSH.Mixed.Impact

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
  {a c z : PortRef α M V D₀ b Aux g.d}
  {i j k q r m : Nat}

open Journal Hot
variable {t t' x y : Incidence.Program α M V D₀ b Aux g.d}

variable {J : Dispatching F} {E : Ledger F} {A : AuditCap α M (Record D₀ M V b Aux) g.d}
    {u : Start p M V} {o : Ticket p M V} {d₀ : Bid p M V}
variable {B : Stored p M V} {r₀ : Claim p M V A}
    {X : Type} {phi : AnswerKey p M V A → Incidence.Program α M V D₀ b Aux g.d →
      Incidence.Program α M V D₀ b Aux g.d → X}

variable {S S₁ S₂ : RegisterState α M V D₀ b Aux g.d} {z₀ : Mandate p M V}


theorem Canonical.tagged {t : Tape α M D d} {w : Journal α M D d} (a : Canonical t)
    (ne : 0<headAt t) :
    Paid (w++finish t) i ↔ Paid w i ∨ i=headAt w+headAt t := by
  rcases a with rfl|⟨u,x,rfl⟩
  · exact False.elim (Nat.lt_irrefl _ ne)
  rw [added,head_advance,Nat.add_assoc]
  rfl

theorem Almanac.paid_rebuild {x y : Tape α M D g.d}
    {w : Journal α M D g.d} {F : Almanac T R s C L D}
    (h : PacketSpec.Recent p) (e : Canonical x) (ne : 0<headAt x) :
    Paid (F.rebuild w h x y) (headAt w+headAt x) := by
  by_cases k : F.rewriteable w h x y
  · obtain ⟨a,b,c,rfl,m⟩ := k
    rw [F.rebuild_yes m]
    have d₁ : 0<headAt b := by
      have u := m.2.2.2.2.2.1
      rw [head_advance] at u
      omega
    by_cases d : 0<headAt c
    · apply (m.2.2.1.tagged d).mpr
      right;simp only [head_advance,finish_head,Nat.add_assoc]

    apply (past (by simp only [head_advance,finish_head];omega)).mpr
    apply (m.2.1.tagged d₁).mpr
    right;simp only [head_advance,finish_head];omega
  rw [F.rebuild_no k]
  exact (e.tagged ne).mpr (.inr rfl)

namespace Dossier

variable (S)
def actual (w : Journal α M (Record D₀ M V b Aux) g.d) (x : Incidence.Program α M V D₀ b Aux g.d)
    (o : Mandate p M V) := if o.aim.general then w++finish x else attach w x
variable {S}

@[simp] theorem actual_erase : erase (actual w x z₀)=erase w++x := by
  unfold actual
  split <;> simp only [attach,erase_add,erase_finish,returns]

@[simp] theorem actual_head : headAt (actual w x z₀)=headAt w+headAt x := by
  rw [←erase_head,actual_erase,head_advance,erase_head]

theorem actual_paid (k : Canonical x) (ne : 0<headAt x) :
    Paid (actual w x z₀) i ↔ Paid w i ∨ i=headAt w+headAt x ∧ z₀.aim.general := by
  unfold actual
  split
  · next h => simp only [h,and_true,k.tagged ne]
  next h =>
    rw [attach,full]
    simp [h]

end Dossier
end
end GSH.Mixed.Cold

