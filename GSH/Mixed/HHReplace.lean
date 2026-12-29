module

public import GSH.Mixed.HHLength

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


theorem Parted.replace (h : Parted F (attach w t) (attach v t) l l' r r')
    {f : Journal α M (Record D₀ M V b Aux) g.d}
    (name : headAt w+r'=headAt v+r)
    (high : r≤headAt w) (act : Attend (F.changed (attach w t)) (headAt w))
    (same : erase f=t) :
    Parted F (w++f) (v++f) l l' r r' := by
  have first := Stamps.append_right w same
  have second := Stamps.append_right v same
  have a := first.observed act.1
  have b₀ := second.observed ((h.attend high name).mp act).1
  refine ⟨?_,h.aligned,?_,?_,(attended_same a high).mp h.prior,
    (attended_same b₀ (by omega)).mp h.other,?_⟩
  · rw [←first.same,←second.same]
    exact h.suffix
  · rw [←first.same]
    exact h.first
  · rw [←second.same]
    exact h.second
  intro m pos
  by_cases early : r+m≤headAt w
  · rw [←first.old _ early,←second.old _ (by omega)]
    exact h.payments m pos
  rw [future (by omega),future (by omega : headAt v<r'+m),
    show r+m-headAt w=r'+m-headAt v by omega]

theorem Parted.update (h : Parted F (attach w (x++y)) (attach v (x++y)) l l' r r')
    (name : headAt w+r'=headAt v+r)
    (high : r≤headAt w) (act : Attend (F.changed (attach w (x++y))) (headAt w))
    (d : Mandate p M V) :
    Parted F (attach (d.entered F w x y) y) (attach (d.entered F v x y) y)
        l l' r r' := by
  obtain ⟨u,k,k',txt⟩ := (h.tighten high name act).entered d
  have left : erase (u++Journal.plain y)=x++y := by rw [erase_add,txt,returns]
  simp only [attach,k,k',List.append_assoc]
  exact h.replace name high act left

end
end GSH.Mixed.Cold
