module

public import GSH.Mixed.PartedV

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


variable {q' r' j' i' : Nat} {δ : Int}
    {a' c' z' : PortRef α M V D₀ b Aux g.d}
    {m₀ m₁ : Message p}

variable {l l' : Nat}


theorem Dispatching.missing (J : Dispatching F)
    (none : PortRef.normalized L t i=Option.none) : J.fallback t i=T.zero := by
  rw [fallback,none]
  cases J.closing t i <;> rfl


namespace Parted
variable (h : Parted F w v l l' r r')
include h


theorem last (J : Dispatching F) (u : a.Own c L (erase w))
    (pos : r≤c.output) (e : c.output+r'=i'+r) :
    J.fallback (erase w) c.output=J.fallback (erase v) i' := by
  obtain ⟨a',c',y,f,g⟩ := h.own u pos
  obtain rfl : i'=c'.output := by have := g.output;omega
  have f₀ := h.suffix.own_far u (by have := h.far pos;omega)
  have d₀ := h.suffix.debit (reg:=J.reg) J.ready u.start.1 y.start.1 (h.moved f) f₀
  have lo : l<a.output := by
    apply Nat.lt_of_not_ge
    intro bad
    have := (F.line (erase w)).ordered s.δ bad
    have := (F.measured _ h.ok).pos
    omega
  have high := Nat.lt_of_lt_of_le lo u.order
  rw [J.fallback_exact u,J.fallback_exact y,d₀,h.suffix.segment (h.map f.output)
    (h.map g.output) lo high]
  unfold PortRef.gain
  rw [g.kind,g.saved]

theorem fallback (J : Dispatching F) (pos : r≤headAt w) :
    J.fallback (erase w) (headAt w)=J.fallback (erase v) (headAt v) := by
  cases e : PortRef.normalized L (erase w) (headAt w) with
  | some z =>
    obtain ⟨a,k,p,_⟩ := PortRef.reads_norm e
    obtain ⟨c,u⟩ := k.last_owner (by rw [erase_head,p]) F.length_pos
    rw [←p]
    exact h.last J u (by omega) (by rw [p];exact h.size)
  | none =>
    cases f : PortRef.normalized L (erase v) (headAt v) with
    | some z =>
      obtain ⟨a,k,p,_⟩ := PortRef.reads_norm f
      obtain ⟨c,u⟩ := k.last_owner (by rw [erase_head,p]) F.length_pos
      rw [←p]
      exact (h.symm.last J u (by have := h.size;omega) (by rw [p];exact h.size.symm)).symm
    | none => rw [J.missing e,J.missing f]

end Parted

theorem Parted.balance (J : Dispatching F)
    (h : Parted F (attach w t) (attach v t) l l' (headAt w) (headAt v)) :
    J.balance w t=J.balance v t := by
  rw [Dispatching.balance,Dispatching.balance,
    h.fallback J (by simp only [attach,head_advance];omega)]

end
end GSH.Mixed.Cold

