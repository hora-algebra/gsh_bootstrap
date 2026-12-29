module

public import GSH.Mixed.Pushed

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
abbrev Stored (p : Param) (M V : Type) := Hot.Register p.L (Content p M V)
abbrev Claim (p : Param) (M V : Type) {X : Type} (A : Capsule X) :=
  GSH.Pay.Answer (Content p M V) (Publication p M V A)
def code (A : AuditCap α M D d) (w : Journal α M D d)
    (u : Start p M V) (k : Stored p M V) : AnswerKey p M V A :=
  ((A.read w,u),k)

variable {B : Stored p M V} {r₀ : Claim p M V A}
    {X : Type} {phi : AnswerKey p M V A → Incidence.Program α M V D₀ b Aux g.d →
      Incidence.Program α M V D₀ b Aux g.d → X}


abbrev Dispatching.Success (J : Dispatching F) (E : Ledger F)
    (A : AuditCap α M (Record D₀ M V b Aux) g.d)
    (w : Journal α M (Record D₀ M V b Aux) g.d) (u : Start p M V)
    (B : Stored p M V) (t : Incidence.Program α M V D₀ b Aux g.d)
    (i j : Nat) (r₀ : Claim p M V A) :=
  (J.record E A w u t).Successful E.times U Content.target t
    (Register.reveal Content.target B) i j r₀

namespace Covered
variable (H : Covered J E A)
include H

theorem akin (w : Journal α M (Record D₀ M V b Aux) g.d) :
    Similar J E A (A.specimen (A.read w)) w := ⟨H,A.read_specimen w⟩

theorem twin :
    ((J.press E A phi).agenda.poll (A.read w,u) t).Twin (J.record E A w u t) := by
  have h := H.akin w
  refine ⟨funext fun i => h.notice t i u,rfl,?_,?_,?_,?_,?_,?_⟩
  · intro i;have eq := congrArg Request.pos (h.ask u t i);exact eq
  · intro i;have eq := congrArg Request.terminal (h.ask u t i);exact eq
  · intro i;have eq := congrArg Request.general (h.ask u t i);exact eq
  · intro i;have eq := congrArg Request.order (h.ask u t i);exact eq
  · intro i;have eq := congrArg Request.correction (h.ask u t i);exact eq
  exact fun i => h.beat t (i-1)

theorem marked :
    (J.press E A phi).agenda.focus (code A w u B) t j=some (i,r₀) ↔
      J.Success E A w u B t i j r₀ :=
  Booklet.paid H.twin (funext ((H.akin w).ask u t))

theorem closes :
    ((J.press E A phi).agenda.poll (A.read w,u) t).defaultCharge=J.balance w t := by
  let v := A.specimen (A.read w)
  have a : J.balance v t=J.balance w t := by
    unfold Dispatching.balance
    rw [(H.akin w).get.2.2.2.2.2.2.2.2.2.1.whole t]
  change (if seals t=0 then T.zero else J.balance v t)=J.balance w t
  rw [a]
  split
  · next c =>
    have e : ¬Through t := fun h => Nat.noConfusion (c.symm.trans h.count)
    rw [Dispatching.balance,ite_eq_right e]
  rfl
end Covered
end
end GSH.Mixed.Cold

