module

public import GSH.Mixed.HHPatch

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


theorem max_edge (e : SharedPast E w v q q' j j' x₀ x₁ u u')
    (link : PairAt q q' j j' r r') (late : q<r) :
    max x₀ r+r'=max x₁ r'+r := by
  have a := link.later late
  rcases e with z|⟨l,b,_⟩
  · omega
  have := b.later l
  omega

theorem pivot (ar : Arrived J E S t)
    (live : Attend (F.changed (S.script t)) r)
    (e : S.position t k>r) :
    ∃ i, FirstGap t i ∧ S.position t i=max S.first r ∧
      Attend (F.changed (S.script t)) (S.position t i) := by
  have bound := (bounds S.past t k).2
  change S.position t k≤headAt (S.script t) at bound
  have start : S.first≤headAt (S.script t) := Nat.le_trans (bounds S.past t k).1 bound
  obtain ⟨c,s⟩ := receives (w:=S.past) (t:=t) (Nat.le_max_left S.first r)
    (show max S.first r≤headAt (S.script t) by omega)
  refine ⟨_,c,s,?_⟩
  change S.position t _=max S.first r at s
  rw [s]
  rcases Nat.lt_or_ge r S.first with high|low
  · rw [Nat.max_eq_left (Nat.le_of_lt high)]
    exact ar.first_live (by omega)
  rwa [Nat.max_eq_right low]


namespace HHJoint
variable (a₁ : HHJoint J E S x t S₁ x' t' q q' j j' l l' r r')
include a₁


theorem stretch (a : HHAward J E S (x++t) S₁ (x'++t') q q' j j' i i' h₀ h₁ d₀)
    (gen : d₀.plan.aim.general) :
    (F.line (erase (S.script (x++t)))).chart.step r p.hist<S.position (x++t) h₀ := by
  have bound := a₁.left.far a.old a.left gen
  have reach := a₁.seam.horizon.early
  have z := a₁.seam.horizon
  have t₀ := literal_steps z.oldPending
    (Nat.le_trans (Nat.le_of_lt ((F.changed _).next_adv _)) z.later)
    z.part.prior (a.old.ordinary a.ordinary).2.2.1 (k:=p.hist+1) (by omega) (by omega)
  exact Nat.lt_of_lt_of_le (Chart.adv _ _) t₀


end HHJoint

end Dossier
end
end GSH.Mixed.Cold

