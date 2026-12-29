module

public import GSH.Mixed.Recorded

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



structure Phase (J : Dispatching F) (E : Ledger F)
    (v : Journal α M (Record D₀ M V b Aux) g.d)
    (S : RegisterState α M V D₀ b Aux g.d)
    (w : Journal α M (Record D₀ M V b Aux) g.d)
    (t : Incidence.Program α M V D₀ b Aux g.d) : Prop where
  previous : Enrolled J E S w t
  later : Accounted J E v S w t

def Entire (J : Dispatching F) (E : Ledger F)
    (v : Journal α M (Record D₀ M V b Aux) g.d) :=
  Phase J E v (initial α M V _ _ p) [] (erase v)

theorem Entire.exists (J : Dispatching F) (E : Ledger F) (seg : Segment L t) :
    ∃ v, Entire J E v ∧ erase v=t := by
  obtain ⟨v,e⟩ := account_for J E (initial α M V _ _ p) [] t
  have f : erase v=t := by
    rw [e.text]
    simp only [attach,List.nil_append,returns]
  exact ⟨_,by rw [Entire,f];exact ⟨.start seg,e⟩,f⟩

theorem Entire.entered (u : Entire J E v) (e : Arrived J E S t)
    (same : erase v=erase S.past++t) : ∃ w, Phase J E v S w t := by
  induction e with
  | start =>
    have eq := u
    rw [Entire,same] at eq
    exact ⟨_,eq⟩

  | paid _ k o ih =>
    rw [advance_erase,List.append_assoc,List.take_append_drop] at same
    obtain ⟨w,a⟩ := ih same
    exact ⟨_,.paid a.previous k o,a.later.resume k o⟩

namespace Phase
variable (a : Phase J E v S w t)
include a

theorem reached : Arrived J E S t := a.previous.arrived
theorem held : Held F S w t := a.previous.held
theorem text : erase v=erase S.past++t := by
  simp only [a.later.text,attach,erase_add,returns,a.held.text]

theorem next (e : S.Due J E t i j d₀) (o : d₀.plan.mode≠Pay.Mode.terminalV) :
    Phase J E v (S.advance F t j d₀.plan) (actual w (t.take j) d₀.plan) (t.drop j) :=
  ⟨a.previous.paid e o,a.later.resume e o⟩

theorem route : (F.changed v).bound=(F.changed (S.script t)).bound := by
  rw [a.held.link.stop]
  simp only [Almanac.changed,a.later.text,Journal.route]

theorem word : erase v=erase (S.script t) := by rw [a.later.text,←a.held.same]

theorem live {q : Nat} : Alive (F.changed v) q ↔ Alive (F.changed (S.script t)) q := by
  simp only [Alive,Almanac.changed,Journal.route,a.word]

theorem cost (δ q : Nat) :
    (F.changed v).clock δ q=(F.changed (S.script t)).clock δ q := by
  simp only [Almanac.changed,Journal.cost,a.word]

theorem present (quiet : S.Quiet J E t (q+1))
    (early : S.first≤i) (left : i≤S.position t q) :
    Attend (F.changed (S.script t)) i ↔ Attend (F.changed v) i := by
  by_cases valid : i<(F.changed (S.script t)).bound
  · rw [a.held.attend early]
    exact attended_same (a.later.uncovered a.held quiet left valid) (Nat.le_refl _)
  constructor
  · exact fun h => (valid h.1).elim
  intro h
  have e := h.1
  rw [a.route] at e
  exact (valid e).elim

theorem aligned (quiet : S.Quiet J E t (q+1))
    (early : S.first≤i) (left : i≤S.position t q)
    (valid : i<(F.changed v).bound) :
    block (F.changed (S.script t)) i+block (F.changed v) S.first=
      block (F.changed v) i+block (F.changed (S.script t)) S.first := by
  rw [a.route] at valid
  have e := a.later.uncovered a.held quiet left valid
  unfold block
  rw [←e.label (e.pick 0) early,←e.label (e.pick 0) (Nat.le_refl _)]
  exact a.held.count early

end Phase

end Dossier
end
end GSH.Mixed.Cold

