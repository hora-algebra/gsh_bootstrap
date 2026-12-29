module

public import GSH.Mixed.AtTime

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



open GSH.Pay (Goal)
def safeGeneral (k : Nat) (o : Goal) :=
  ∀ n r, o=.general n r → k≤n

theorem safe_adjust (goal : Goal) (q : goal.adjust p.L i=some (.general j k)) : p.L.k≤j := by
  cases goal with
  | general => exact (GSH.Pay.age_reference q).1
  | orbit => simp only [Goal.adjust] at q;split at q <;> cases q
  | terminal => simp only [Goal.adjust] at q;split at q <;> cases q

theorem safe_explicit {o : Goal} (ok : Goal.explicitOK p.L o) : safeGeneral p.L.k o := by
  rintro n r rfl
  exact (of_decide_eq_true (show decide _=true from ok)).1

theorem safe_high (k : p.L.k≤(p.L.H+1)/2) {o : HName p}
    (h : o.fresh) : safeGeneral p.L.k o.goal := by
  unfold HName.goal
  split
  · intro n r e;contradiction
  rintro n r e
  obtain ⟨rfl,_⟩ := Goal.general.inj e
  exact Nat.le_trans k h

theorem safe_low (k : p.L.k≤m) {o : LowPlan p M V}
    (h : o.fresh m) : safeGeneral p.L.k o.goal := by
  unfold LowPlan.goal
  split
  · intro n r e;contradiction
  next a e =>
    unfold VName.goal
    split
    · intro n r f;contradiction
    rintro n r f
    obtain ⟨rfl,_⟩ := Goal.general.inj f
    exact Nat.le_trans k (h _ e)

theorem safe_order {K : Type} {m : Pay.Order K} {bank : Pay.Tape K}
    {packet : Pay.Packet K} (ok : m.prepare p.L bank=some (.h packet)) :
    safeGeneral p.L.k packet.target := by
  cases m with
  | skip => contradiction
  | issueH a =>
    simp only [Pay.Order.prepare] at ok
    split at ok
    · next e => cases ok;exact safe_explicit e
    contradiction
  | recallV a =>
    cases l : Pay.Tape.lookup p.L bank a with
    | none => simp [Pay.Order.prepare,l] at ok
    | some q => cases j : q.target.adjust p.L a <;> simp [Pay.Order.prepare,l,j] at ok

theorem safe_next {o : Ticket p M V} {m : Mandate p M V} {bank : Pay.Tape (Content p M V)}
    {x : Int} (ok : (m.next x ((m.command x).install p.L bank)).ticket=some o) :
    safeGeneral p.L.k o.plan.aim.target := by
  cases e : (m.command x).install p.L bank with
  | none => rw [e] at ok;contradiction
  | some v =>
    rw [e] at ok
    obtain ⟨f,r,_,k,b,_,_⟩ := Mandate.installed_data e
    rw [Start.ticket,b] at ok
    cases f with
    | inr a =>
      obtain ⟨a,g,c⟩ := a
      change Option.map _ (g.plan.goal.adjust p.L a.val)=some _ at ok
      obtain ⟨goal,h,rfl⟩ := Option.map_eq_some_iff.mp ok
      change safeGeneral p.L.k goal
      exact fun j k z => safe_adjust _ (z ▸ h)

    | inl act =>
      change some (⟨.high act.action act.target.goal,act.b⟩ : Ticket p M V)=some _ at ok
      obtain rfl := Option.some.inj ok
      have v₀ := (Mandate.installed e).2.1
      cases v with
      | h raw =>
        have l := safe_order v₀
        simp only [Mandate.propose] at k
        split at k
        · contradiction
        split at k
        · next yes =>
          cases k
          rw [yes.2] at l
          exact l
        contradiction
      | v =>
        simp only [Mandate.propose] at k
        split at k
        · split at k <;> cases k
        contradiction

end
end GSH.Mixed.Cold

