module

public import GSH.Mixed.HHSafe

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


theorem general_cap (d : Hearing J E (S.script t) S.start S.first role i c₀ k h₀ o)
    (target : o.plan.aim.target=.general i₂ m) :
    block (F.changed (S.script t)) h₀≤
      block (F.changed (S.script t)) ((F.changed (S.script t)).chart.step k i₂)+400 := by
  have e := d.target.2.2.1
  rw [target] at e
  let P := F.changed (S.script t)
  let z := P.chart.step k i₂
  have name : P.Names s.δ k h₀ ⟨i₂,m⟩ := e.2
  have f : Orbit P k z := ⟨name.reference_live,i₂,rfl⟩
  have c : Attend P z := Orbit.add d.seat f
  have cost : (F.line (erase (S.script t))).clock s.δ h₀≤
      (F.line (erase (S.script t))).clock s.δ z+2000*s.δ := by
    rw [←Journal.cost _ (S.script t),←Journal.cost _ (S.script t) _ z]
    exact name.maxCost
  exact delay_cost (t:=t) (F.measured _ d.ok) (Nat.le_of_lt name.before)
    (Nat.le_trans d.past (Nat.le_trans d.early f.le)) c name.alive cost


namespace HHRun
variable (a₁ : HHRun J E S x t q)
include a₁


theorem flight (won : S.Granted J E (x++t) k₂ h₀ d₀)
    (gap : FirstGap (x++t) h₀)
    (order : Hearing J E (S.script (x++t)) S.start S.first role i c₀ k
      (S.position (x++t) h₀) o) (plan : d₀.plan=o.plan)
    (n m : Nat) (kind : o.plan.aim.target=.general n m) :
    q<(F.changed (S.script (x++t))).chart.step k n := by
  have far := a₁.far won gap (by rw [plan,Aim.general,kind])
  have limit := general_cap order kind
  apply Nat.lt_of_not_ge
  intro low
  have bound : block (F.changed (S.script (x++t))) ((F.changed (S.script (x++t))).chart.step k n)≤
      block (F.changed (S.script (x++t))) q := Line.label_mono _ low
  omega

theorem scheduled (won : S.Granted J E (x++t) k₂ h₀ d₀)
    (gap : FirstGap (x++t) h₀)
    (order : Hearing J E (S.script (x++t)) S.start S.first role i c₀ k
      (S.position (x++t) h₀) o) (plan : d₀.plan=o.plan)
    (close : block (F.changed (S.script (x++t))) (S.position (x++t) h₀)≤
      block (F.changed (S.script (x++t))) q+p.hist+11999) :
    Attend (F.changed (S.script (x++t))) (S.position (x++t) h₀) := by
  apply order.target.ordinary order.seat
  cases e : o.plan.aim.general with
  | false => rfl
  | true =>
    have f := a₁.far won gap (by rw [plan,e])
    omega


end HHRun

end Dossier
end
end GSH.Mixed.Cold

