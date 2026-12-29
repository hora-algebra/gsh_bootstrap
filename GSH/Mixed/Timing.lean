module

public import GSH.Mixed.Arc

@[expose] public section

/-!
Actual relative cost between marked points. A request for
a cutoff or bounded count is a finite-state test even across
an unbounded pure interval, including a zero-cost desert.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}
variable {T : Action α M V} {R : Raw α g}

structure Timing (good : Tape α M D d → Prop) (P : Tape α M D d → Line) : Prop where
  symbols : Listed (Symbol α M D d)
  regular : Observable good
  live : Probe (fun t i => good t ∧ Alive (P t) i)

namespace Timing

theorem chart (T : Action α M V) (R : Raw α g)
    (w : Wide s g.d L) (ha : Listed α) (hm : Listed M) (hd : Listed D)
    (C : Code α M) (stop : Tape α M D g.d → Nat) (ruler : Tape α M D g.d → Ruler s)
    (limit : Probe (fun t i => i<stop t)) :
    Timing (Tape.WellFormed L) (fun t => (Tape.timeline T R s C t (stop t) (ruler t)).line) :=
  ⟨Symbol.listed _ R.letter ha hm hd,syntax_regular ha hm hd L,
    Probe.live T R w ha hm hd C stop ruler limit⟩

variable {good : Tape α M D d → Prop} {P : Tape α M D d → Line}
variable (F : Timing good P) (δ : Nat)

theorem pays {t : Tape α M D d} (ok : good t) (i : Nat) :
    measure (fun t n => good t ∧ (P t).tick δ n=1) t i=(P t).clock δ i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [measure,Line.clock_succ,ih]
    have := (P t).unit δ i
    simp only [ok,true_and]
    split <;> omega

include F

theorem coverage (n : Nat) :
    Arc (fun t i j => good t ∧ (P t).clock δ i+n ≤ (P t).clock δ j) := by
  let score := measure (fun t i => good t ∧ (P t).tick δ i=1)
  have pay : Arc (fun t i j => min n (score t j - score t i)) := measured (Probe.tick F.live δ) F.symbols n
  apply ((Arc.literal F.regular).two pay (fun a d => a ∧ n≤d)).iff
  intro t i j le _
  by_cases h : good t
  · unfold score
    rw [pays _ h i,pays _ h j]
    simp only [h,true_and]
    have e := (P t).ordered δ le
    have i0 : (P t).clock δ j - (P t).clock δ i + (P t).clock δ i=(P t).clock δ j := Nat.sub_add_cancel e
    omega
  simp [h]

theorem within (n : Nat) :
    Arc (fun t i j => good t ∧ (P t).clock δ j ≤ (P t).clock δ i+n) := by
  apply ((Arc.literal F.regular).two (F.coverage δ (n+1)) (fun a b => a ∧ ¬b)).iff
  intro t i j _ _
  by_cases h : good t
  · simp only [h,true_and];omega
  simp [h]

theorem visible :
    Arc (fun t i j => good t ∧ (P t).Visible δ i j) := by
  apply ((Arc.right F.live).two (F.within δ (300*δ)) And).iff
  intro t i j le _
  constructor
  · rintro ⟨⟨h,l,y⟩,_,k⟩
    exact ⟨h,l,y,le,k⟩
  · rintro ⟨h,v⟩
    exact ⟨⟨h,v.live,v.valid⟩,h,v.close⟩

end Timing
end
end GSH.Mixed.Cold
