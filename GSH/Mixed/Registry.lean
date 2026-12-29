module

public import GSH.Mixed.Review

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


theorem installed_ask :
    J.applyFor E S.past S.start t 0 j d₀ ↔
      ∃ o, S.start.ticket=some o ∧ F.Travel S.past t 0 j o ∧
        Almanac.payoff (T:=T) t 0 j o=d₀ := by
  simp [Dispatching.applyFor,Shots.Submitted,Dispatching.ordered_base,and_assoc]

theorem installed_granted :
    S.Granted J E t 0 j d₀ ↔ J.applyFor E S.past S.start t 0 j d₀ ∧
      ((S.sample J E t).notice 0).present ∧ (S.poll J E t).Wins 0 ∧
      S.admitted F t j d₀.plan :=
  ⟨fun ⟨a,b,c,_,e⟩ => ⟨a,b,c,e⟩,fun ⟨a,b,c,d⟩ => ⟨a,b,c,.inr (.inl rfl),d⟩⟩

namespace Equivalent
variable (h : Equivalent E S S₁ t)
include h


theorem coincident : S₁.first=S.first := h.base

theorem same_span (j : Nat) : S.span F t j=S₁.span F t j := by
  have a : Almanac.permitted L (S.script t) := h.ok
  have z := h.elapsed_at j
  simp only [List.length_nil,Nat.zero_add,List.nil_append] at z
  rw [span,span,capElapsed,capElapsed,ite_eq_left a,ite_eq_left h.valid,←h.coincident,z]

theorem funds (j : Nat) : S.uncut F t j=S₁.uncut F t j := by
  funext m
  by_cases u : m<S₁.span F t j
  · simpa using h.shared j m u
  rw [uncut,uncut,Pay.Tape.advance,Pay.Tape.advance,h.same_span,ite_eq_right u,ite_eq_right u]
  rw [table,table,h.cache_eq]

theorem money (j : Nat) (d : Mandate p M V) :
    S.aperture F t j d=S₁.aperture F t j d := by rw [aperture,aperture,h.funds]

theorem endorsement (j : Nat) (d : Mandate p M V) :
    S.admitted F t j d ↔ S₁.admitted F t j d := by
  rw [admitted,admitted,h.same_span,h.money]

theorem alignment (J : Dispatching F) :
    (S.sample J E t).Aligned (S₁.sample J E t) := by
  have a : (S.sample J E t).Match (S₁.sample J E t) 0 := h.board J
  apply a.align _ rfl rfl
  change (Message.old (S.start.held S.first)).notice 0=
    (Message.old (S₁.start.held S₁.first)).notice 0
  rw [h.start_eq,h.coincident]

theorem application :
    J.applyFor E S.past S.start t 0 j d₀ ↔ J.applyFor E S₁.past S₁.start t 0 j d₀ := by
  rw [installed_ask,installed_ask,h.start_eq]
  have e (o : Ticket p M V) : F.Travel S.past t 0 j o ↔ F.Travel S₁.past t 0 j o :=
    by simpa using h.travel 0 j o
  simp only [e]

theorem grants :
    S.Granted J E t i j d₀ ↔ S₁.Granted J E t i j d₀ := by
  cases i with
  | succ i => simpa using (h.toOutlook.grants (J:=J) (i:=i) (j:=j) (d₀:=d₀))
  | zero =>
    rw [installed_granted,installed_granted,h.application,h.endorsement]
    apply and_congr_right
    intro b
    have a := h.application.mpr b
    have h₀ := h.alignment J
    rw [←h₀.notice]
    apply and_congr_right
    intro p₀
    have z := Dispatching.charge (A:=Capsule.still _) a
    have y := Dispatching.charge (A:=Capsule.still _) b
    apply and_congr _ Iff.rfl
    apply h₀.owner p₀ <;> unfold sample <;> rw [z,y] <;> rfl

theorem resume (pay : S₁.Granted J E t i j d₀) (ord : d₀.plan.mode≠Pay.Mode.terminalV) :
    Equivalent E (S.advance F t j d₀.plan) (S₁.advance F t j d₀.plan) (t.drop j) := by
  have u : S.aperture F ([]++t) (([] : List Unit).length+j) d₀.plan=
      S₁.aperture F t j d₀.plan := by simpa using h.money j d₀.plan
  simpa using h.resumed h.typed h.pilot h.warm (.refl _) u (fun _ => .inl rfl) pay ord

end Equivalent

end Dossier
end
end GSH.Mixed.Cold

