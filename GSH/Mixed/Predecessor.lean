module

public import GSH.Mixed.Medal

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

variable {packet : Pay.Packet (Content p M V)} {live : 0<count (F.changed v)}
    {history : Nat → Nat → Option Nat}


variable {age : Age p} {letter : RightPacket p M V} {price : M → V}
    {explicit : Explicit p M V} {bank : Pay.Tape (Content p M V)}
    {hit : Int} {child : Pay.Owner (Content p M V)}


variable {i' j' : Nat}
    {w' : Journal α M (Record D₀ M V b Aux) g.d} {d₁ : Bid p M V}



theorem Phase.prev (h : Phase J E v S w t)
    (owner : S.start.owner≠none) :
    ∃ S₁ w₁ t₁ i₁ j₁ d, Crossing J E v S₁ w₁ t₁ i₁ j₁ d ∧
      S=S₁.advance F t₁ j₁ d.plan ∧ t=t₁.drop j₁ ∧
      w=actual w₁ (t₁.take j₁) d.plan := by
  obtain ⟨r,pay⟩ := h
  cases r with
  | start => exact (owner rfl).elim
  | paid seen u o =>
    exact ⟨_,_,_,_,_,_,⟨⟨seen,.step u o pay⟩,u,o⟩,rfl,rfl,rfl⟩

theorem Granted.earlier_owner (h : S.Granted J E t 0 j d₀) :
    ∃ z o, S.start.owner=some z ∧ Residual.remaining z=some o ∧
      o.plan=d₀.plan := by
  obtain ⟨_,o,k,_,rfl⟩ := h.applied
  obtain ⟨_,e⟩ := Dispatching.ordered_base.mp k
  obtain ⟨z,m,n⟩ := Option.bind_eq_some_iff.mp e
  exact ⟨z,o,m,n,rfl⟩

theorem Granted.earlier (h : S.Granted J E t 0 j d₀) : S.start.owner≠none := by
  obtain ⟨z,_,e,_⟩ := h.earlier_owner
  rw [e];exact nofun

theorem Granted.earlier_v (h : S.Granted J E t 0 j d₀) (m : low d₀.plan) :
    ∃ age v p₀, S.start.owner=some (Parent p age v p₀) := by
  obtain ⟨x,o,z,k,v⟩ := h.earlier_owner
  cases x with
  | inl => cases k;rw [←v] at m;contradiction
  | inr y => exact ⟨_,_,_,z⟩

theorem Granted.earlier_h (h : S.Granted J E t 0 j d₀) (m : ¬low d₀.plan) :
    ∃ o, S.start.owner=some (.inl o) := by
  obtain ⟨x,o,z,k,v⟩ := h.earlier_owner
  cases x with
  | inl => exact ⟨_,z⟩
  | inr y =>
    obtain ⟨_,_,_⟩ := y
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp k
    rw [←v] at m
    exact (m trivial).elim

theorem Crossing.later (h : Crossing J E v S w t i j d₀) :
    (medal F v S t i j d₀).born<2*(medal F v S t i j d₀).hit := by
  have l := h.positive
  dsimp only [medal]
  by_cases old : i=0
  · subst i
    obtain ⟨S₀,w₀,t₀,m,n,k,p,rfl,_⟩ := h.phase.prev h.granted.earlier
    have d : (S₀.advance F t₀ n k.plan).position t (0-1)=S₀.position t₀ n :=
      advance_first
    rw [d] at l
    rw [d]
    have := p.positive
    omega
  have := h.mature old
  have := E.first
  omega

end Dossier
end
end GSH.Mixed.Cold

