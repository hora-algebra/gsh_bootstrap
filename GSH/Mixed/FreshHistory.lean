module

public import GSH.Mixed.InsertPast
public import GSH.Mixed.References

@[expose] public section

/-!
After a true general payment the rewritten path has a known
history. In the fallback case the old path is tag-free for at
least the required number of transitions before insertion.
-/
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

theorem Granted.new_window (h : S.Granted J E t i j d₀)
    (gen : d₀.plan.aim.general) (reach : Arrived J E S t)
    (safe : Reserves J) (lower : 0<p.hist) (space : p.hist≤p.L.k) :
    let l := (S.advance F t j d₀.plan).script (t.drop j)
    KnownWindow (F.line (erase l)) (F.changed l) p.hist (S.position t j) := by
  dsimp only
  rw [advance_full,script,advance,Mandate.entered,ite_eq_left gen]
  by_cases done : F.rewriteable S.past d₀.plan.history.recent (t.take j) (t.drop j)
  · obtain ⟨a,b,c,e,z⟩ := done
    have u := z.journey
    rw [←e,List.take_append_drop] at u
    exact ⟨_,_,u⟩
  have ok := h.real_target gen
  have ext := h.extended ok (w:=S.past) ⟨rfl,.inl rfl⟩ gen
  rw [F.rebuild_no done,Almanac.changed]
  rw [actual,ite_eq_left gen] at ext
  dsimp only [script]
  rw [←ext.same]
  apply KnownWindow.at_insert (P:=F.line (erase (S.script t))) (r:=S.position t (i-1)) lower ext (h.ordinary ok).2.2
  · exact Nat.lt_of_le_of_lt (Nat.add_le_add_left space _) (h.age gen reach safe)
  intro r u
  rw [attach,full] at u
  exact Nat.le_trans u.bounds.2 (Nat.le_add_right _ _)

end Dossier
end
end GSH.Mixed.Cold

