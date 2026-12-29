module

public import GSH.Mixed.Represented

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

variable {age : Age p} {letter : RightPacket p M V} {price : M → V}
    {packet item : Pay.Packet (Content p M V)} {entry : Cached p M V}
    {goal : Pay.Goal}


structure Endorsed (S : RegisterState α M V D₀ b Aux g.d)
    (age : Age p) (price : M → V) (d : Mandate p M V) : Prop where
  hist : d.history=S.start.past
  request : d.installation=some (.inl ⟨age,true,price⟩)
  zone : d.mode=.orbitH age.val ∨ ∃ n, d.mode=.orbitV n ∧ age.val<n

namespace Endorsed
variable (h : Endorsed S age price z₀)
include h

theorem order : z₀.order=.recallV age.val := by rw [Mandate.order,h.request];rfl

theorem permit : z₀.mode.permit z₀.order := by
  rw [h.order]
  rcases h.zone with e|⟨_,e,_⟩
  · rw [e,Pay.Mode.permit,decide_eq_true (Eq.refl _)]
  rw [e];rfl

theorem ordinary : ¬z₀.aim.general := by
  obtain e|⟨_,e,_⟩ := h.zone
  · cases z₀ with
    | high a g => cases g <;> first | contradiction | exact Bool.false_ne_true
    | low a k g => cases g <;> contradiction
  cases z₀ with
  | high a g => cases g <;> contradiction
  | low a k g => cases g <;> first | contradiction | exact Bool.false_ne_true

theorem width : age.val<z₀.mode.width p.L := by
  rcases h.zone with e|⟨_,e,l⟩
  · rw [e,Pay.Mode.width]
    exact Nat.lt_min.mpr ⟨age.isLt,Nat.lt_succ_self _⟩
  rw [e,Pay.Mode.width]
  exact Nat.lt_min.mpr ⟨age.isLt,Nat.lt_of_lt_of_le l (Nat.le_max_right ..)⟩

theorem ready (pos : 0<m)
    {bank : Pay.Tape (Content p M V)} (read : (Pay.Tape.lookup p.L bank age.val).isSome) :
    z₀.mode.ready p.L m bank := by
  rcases h.zone with e|⟨_,e,up⟩
  · rw [e,Pay.Mode.ready,decide_eq_true pos,read];rfl
  rw [e,Pay.Mode.ready]
  exact decide_eq_true ⟨pos,by omega⟩

theorem short (x : Int) (bank : Pay.Tape (Content p M V)) :
    (z₀.command x).install p.L bank=
      (z₀.command x).install p.L (Pay.Tape.cut (age.val+1) bank) := by
  have e : Pay.Tape.lookup p.L (Pay.Tape.cut (age.val+1) bank) age.val=
      Pay.Tape.lookup p.L bank age.val := by
    simp only [Pay.Tape.lookup,Pay.Tape.cut,ite_eq_left (Nat.lt_succ_self _)]
  simp only [Pay.Receipt.install,Mandate.command,h.order,Pay.Order.prepare,e]

end Endorsed

end Dossier
end
end GSH.Mixed.Cold

