module

public import GSH.Mixed.HHCall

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

variable {k₀ k₁ x₀ x₁ c₁ h₀ h₁ i₀ i₁ j₀ j₁ index : Nat}
  {role : Control.Role} {u' : Start p M V} {o o' : Ticket p M V}
  {e₀ : EarlierOrder p M V} {z₃ z₄ : V}


namespace HHSeam
variable (h : HHSeam J E w v q q' j j' l l' r r')
include h


theorem freshHearing (ok : Equipped J E)
    (shared : SharedPast E w v q q' j j' x₀ x₁ u u')
    (now : q≤i) (later : role=.old → q<x₀)
    (d : Hearing J E w u x₀ role i c₀ k h₀ o) :
    ∃ i' c₁ k' h₁, PairAt q q' j j' k k' ∧ q<k ∧ PairAt q q' j j' h₀ h₁ ∧
      Hearing J E v u' x₁ role i' c₁ k' h₁ o := by
  have choice : ∃ i', PairAt q q' j j' i i' := by
    by_cases old : role=.old
    · have f := later old
      obtain ⟨_,p,_⟩ := shared.resolve_left fun z => Nat.not_le_of_gt f z.1
      rcases d.issue with y|y
      · exact ⟨_,y.2.1 ▸ p⟩
      exact (Dossier.kind_fresh _ (y.1.trans old)).elim
    have yes := d.source
    rw [Notice.sender,ite_eq_right old] at yes
    obtain ⟨i',e,_⟩ := h.active ok now yes
    exact ⟨i',e⟩
  obtain ⟨i',e⟩ := choice
  obtain ⟨c₁,k',first,follow,late,issued,signal,pass⟩ :=
    h.announce ok shared e later d.issue d.source d.early d.seat d.passed
  obtain ⟨h₁,last,dest⟩ := h.pay d.seat follow late d.target
  have := h.blocks e
  have := h.blocks last
  exact ⟨i',c₁,k',h₁,follow,late,last,h.horizon.new.ok,shared.after e d.past,issued,
    signal.present.mp d.source,(e.le follow).mp d.early,(e.le first).mp d.span,
    (first.lt last).mp d.timely,d.regular,h.attend follow d.seat,dest,
    d.waited.imp id (by omega),fun g => by have := d.mature g;omega,pass,
    h.quiet shared e d.clear,h.ahead ok first last signal d.source d.prediction⟩

end HHSeam
end
end GSH.Mixed.Cold
