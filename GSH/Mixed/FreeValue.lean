module

public import GSH.Mixed.ReadValue

@[expose] public section

/-!
Dropping the unsuccessful applications at a free checkpoint,
including all charges to the end even when a terminal V intervenes.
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



namespace Outlook
variable (h : Outlook E S x S₁ t)
include h


theorem free_issue (no : S₁.start.owner=none)
    (d : S.Due J E (x++t) (x.length+i+1) (x.length+j) d₀) :
    S₁.Due J E t (i+1) j d₀ := by
  refine ⟨h.grants.mp d.1,?_⟩
  intro l r b f e
  cases l with
  | zero =>
    obtain ⟨_,m,_,_⟩ := installed_ask.mp f.applied
    rw [Start.ticket,no] at m
    contradiction
  | succ => exact d.2 (h.grants.mpr f) (Nat.add_lt_add_left e _)

theorem free_end (no : S₁.start.owner=none)
    (d : S.Quiet J E (x++t) ((x++t).length+1)) :
    S₁.Quiet J E t (t.length+1) := by
  intro l r b f e
  cases l with
  | zero =>
    obtain ⟨_,m,_,_⟩ := installed_ask.mp f.applied
    rw [Start.ticket,no] at m
    contradiction
  | succ => exact d (h.grants.mpr f) (by rw [List.length_append];omega)

omit h in
theorem levy_add (laws : Laws T) (x t : Tape α M D d) (v y : V) :
    levy T (x++t) v y=levy T t (T.act v (Tape.prod T x)) y := by
  rw [levy,levy,Tape.prod_append laws,T.action]

theorem free_paid (laws : Laws T) (k : Reserves J) (age : p.hist≤p.L.k)
    (no : S₁.start.owner=none) (d : S.Due J E (x++t) (x.length+i+1) (x.length+j) d₀)
    (v : V) : S.value J E (x++t) v=S₁.value J E t (T.act v (Tape.prod T x)) := by
  have u := h.free_issue no d
  rw [d.value,u.value,List.take_append,List.take_of_length_le (Nat.le_add_right x.length j),
    Nat.add_sub_cancel_left,levy_add laws,←List.drop_drop,List.drop_left]
  split
  · rfl
  next g => exact (h.fresh_success k age u.1 g).value J _

theorem free_value (laws : Laws T) (k : Reserves J) (age : p.hist≤p.L.k)
    (no : S₁.start.owner=none) (d : ¬Busy J E S (x++t) x.length) (v : V) :
    S.value J E (x++t) v=S₁.value J E t (T.act v (Tape.prod T x)) := by
  cases e : S.invoice J E (x++t) with
  | none =>
    have end₀ := uncovered e
    rw [Dossier.free_value end₀,Dossier.free_value (h.free_end no end₀),h.finalCharge,levy_add laws]

  | some u =>
    obtain ⟨j,b⟩ := u
    obtain ⟨i,a⟩ := invoice_ok e
    have l : x.length<i := Nat.lt_of_not_ge (fun z => d ⟨_,_,_,a,z⟩)
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show x.length≤j from
      Nat.le_trans (Nat.le_of_lt l) a.1.present)
    have u : i=x.length+(i-x.length-1)+1 := by omega
    rw [u] at a
    exact h.free_paid laws k age no a v

end Outlook

end Dossier
end
end GSH.Mixed.Cold

