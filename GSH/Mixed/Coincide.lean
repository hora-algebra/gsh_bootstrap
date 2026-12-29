module

public import GSH.Mixed.Entries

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

theorem Currency.of_entries
    (e : Entries F (S.script t) (S₁.script t) S.first S₁.first)
    (cache : S₁.table=Transport.tape (S.shift S₁) S.table) : Currency F S S₁ t := by
  have time (j : Nat) : S₁.span F t j=S.span F t j := by
    rw [span,span,capElapsed,capElapsed,ite_eq_left e.first,ite_eq_left e.second]
    exact congrArg (min p.L.d) (e.amount (gap t j)).symm
  refine ⟨time,?_⟩
  intro j
  rw [uncut,uncut,cache,time]
  funext k
  simp only [Transport.tape,Pay.Tape.advance]
  split
  · next low =>
    rw [span,capElapsed,ite_eq_left e.first] at low
    exact e.internal (j:=gap t j) (Nat.lt_of_lt_of_le low (Nat.min_le_right ..))
  rfl

theorem shift_after (j : Nat) (d : Mandate p M V) :
    (S.advance F t j d).shift (S₁.advance F t j d)=S.shift S₁ := by
  rw [shift,advance_first,advance_first]
  unfold position point shift first
  omega

structure Coincide (J : Dispatching F) (E : Ledger F)
    (S S₁ : RegisterState α M V D₀ b Aux g.d)
    (t : Incidence.Program α M V D₀ b Aux g.d) : Prop where
  now : Sounding J E S S₁ t
  amounts : Currency F S S₁ t
  close : J.balance S.past t=J.balance S₁.past t

namespace Coincide
variable (h : Coincide J E S S₁ t)
include h

theorem grants : S.Granted J E t i j d₀ ↔ S₁.Granted J E t i j d₀ :=
  h.amounts.grants h.now

theorem back : S.Quiet J E t j ↔ S₁.Quiet J E t j :=
  ⟨fun a _ _ _ u => a (h.grants.mpr u),fun a _ _ _ u => a (h.grants.mp u)⟩

theorem paid : S.Due J E t i j d₀ ↔ S₁.Due J E t i j d₀ :=
  and_congr h.grants h.back

end Coincide

end Dossier
end
end GSH.Mixed.Cold

