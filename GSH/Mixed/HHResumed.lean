module

public import GSH.Mixed.HHFinished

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

variable {lamp : GSH.Orbit.Lamp α} {Z : D₀.E.Coarse lamp.k}
    {σ : Echo U}

variable {x' y' : Incidence.Program α M V D₀ b Aux g.d}
    {z₁ z₂ : V} {Θ : Nat} {k' a₀ c₀ : Nat}

variable {k₀ k₁ x₀ x₁ c₁ h₀ h₁ i₀ i₁ j₀ j₁ index₀ : Nat}
  {role : Control.Role} {u' : Start p M V} {o o' : Ticket p M V}
  {e₀ : EarlierOrder p M V} {z₃ z₄ : V}

variable {P : Line} {m₂ m₃ : Nat} {z₀' : Mandate p M V}
    {C₀ C₁ : Pay.Tape (Content p M V)}
    {y₀ y₁ : Content p M V}

variable {d₁ : Bid p M V} {role' : Control.Role} {i₂ k₂ : Nat}

namespace Dossier


theorem empty_resume (J : Dispatching F) (E : Ledger F) (laws : Laws T)
    (S : RegisterState α M V D₀ b Aux g.d)
    (t : Incidence.Program α M V D₀ b Aux g.d) (z : V) :
    S.resume J E [] t z=S.value J E t z := by
  rw [resume,List.nil_append,←value_shift J E laws,T.origin]


namespace HHJoint
variable (a₁ : HHJoint J E S x t S₁ x' t' q q' j j' l l' r r')
include a₁


theorem agree (op : Operating J E)
    (a : HHAward J E S (x++t) S₁ (x'++t') q q' j j' i i' h₀ h₁ d₀)
    (d : S.Due J E (x++t) i h₀ d₀)
    (e : S₁.Due J E (x'++t') i' h₁ d₀)
    (next : ∀ z, (S.advance F (x++t) h₀ d₀.plan).value J E ((x++t).drop h₀) z=
      (S₁.advance F (x'++t') h₁ d₀.plan).value J E ((x'++t').drop h₁) z)
    (z : V) : S.resume J E x t z=S₁.resume J E x' t' z := by
  rw [d.resumed op.laws (Nat.le_of_lt (a₁.left.later d.1)),
    e.resumed op.laws (Nat.le_of_lt (a₁.right.later e.1)),ite_eq_right a.ordinary,ite_eq_right a.ordinary,
    levy,levy,a₁.price op a,next]

theorem value (setup : HHSetup J E Θ) (z : V) :
    S.resume J E x t z=S₁.resume J E x' t' z := by
  induction len : t.length using Nat.strongRecOn generalizing S S₁ x t x' t' z with
  | ind n ih =>
    cases v : S.invoice J E (x++t) with
    | none =>
      exact a₁.idle setup.op (uncovered v) (a₁.silence setup.op (uncovered v)) z
    | some k =>
      obtain ⟨h,d⟩ := k
      obtain ⟨i,u⟩ := invoice_ok v
      by_cases terminal : d.plan.mode=Pay.Mode.terminalV
      · exact a₁.end_value setup.op u terminal z
      obtain ⟨i',h',a,u'⟩ := a₁.due setup.op u terminal
      apply a₁.agree setup.op a u u' _ z
      rcases Nat.lt_or_ge (block (F.changed (S.script (x++t))) q+E.radius+10000)
        (block (F.changed (S.script (x++t))) (S.position (x++t) h)) with far|early
      · exact a₁.late setup a far
      have future := a₁.near setup a u u' early
      have decrease : ((x++t).drop h).length<n := by
        have := a₁.left.later u.1
        have := u.1.positive
        rw [List.length_drop,List.length_append] at *
        omega
      intro y
      have k := ih _ decrease future y rfl
      rwa [empty_resume _ _ setup.op.laws,empty_resume _ _ setup.op.laws] at k


end HHJoint

end Dossier
end
end GSH.Mixed.Cold

