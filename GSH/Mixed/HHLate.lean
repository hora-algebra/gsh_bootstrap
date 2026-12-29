module

public import GSH.Mixed.HHLimits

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


namespace HHJoint
variable (a₁ : HHJoint J E S x t S₁ x' t' q q' j j' l l' r r')
include a₁


theorem locates (a : HHAward J E S (x++t) S₁ (x'++t') q q' j j' i i' h₀ h₁ d₀) :
    S.position (x++t) h₀+r'=S₁.position (x'++t') h₁+r := by
  have := (a.link.later (a₁.left.after a.old a.left)).2
  have := a₁.seam.horizon.align
  omega

theorem shifted (a : HHAward J E S (x++t) S₁ (x'++t') q q' j j' i i' h₀ h₁ d₀)
    (gen : d₀.plan.aim.general) :
    Parted F ((S.advance F (x++t) h₀ d₀.plan).script ((x++t).drop h₀))
      ((S₁.advance F (x'++t') h₁ d₀.plan).script ((x'++t').drop h₁)) l l' r r' := by
  have far := a₁.stretch a gen
  have z := a₁.seam.horizon
  have eq := a₁.locates a
  have late : r<S.position (x++t) h₀ := Nat.lt_of_le_of_lt
    (Chart.order_time _ (Nat.zero_le _) _) far
  have late' : r'<S₁.position (x'++t') h₁ := by omega
  have far' : (F.line (erase (S₁.script (x'++t')))).chart.step r' p.hist<
      S₁.position (x'++t') h₁ := by
    have step := z.part.routes.step p.hist
    unfold Almanac.changed at step
    have low : q≤r := Nat.le_trans (Nat.le_of_lt ((F.changed _).next_adv _)) z.later
    have low' : q'≤r' := Nat.le_trans (Nat.le_of_lt ((F.changed _).next_adv _)) z.symm.later
    rw [←(z.oldPending.after _).orbit low] at far
    rw [←(z.newPending.after _).orbit low']
    omega
  obtain ⟨k,b,e,act⟩ := pivot a₁.left.arrived z.part.prior late
  obtain ⟨k',b',e',_⟩ := pivot a₁.right.arrived z.part.other late'
  refine patch z.part a₁.left.arrived.canonical a₁.right.arrived.canonical b b' a.left a.right
    ?_ eq (by omega) act ?_ ?_ ?_ _
  · rw [e,e']
    exact max_edge a₁.record a₁.seam.last
      (Nat.lt_of_lt_of_le ((F.changed _).next_adv _) z.later)
  · have := (a.old.ordinary a.ordinary).2.1
    omega
  · by_cases low : S.first≤r
    · right
      rwa [e,Nat.max_eq_right low]
    exact .inl (by omega)
  · by_cases low : S₁.first≤r'
    · right
      rwa [e',Nat.max_eq_right low]
    exact .inl (by omega)


end HHJoint

end Dossier
end
end GSH.Mixed.Cold

