module

public import GSH.Mixed.Windows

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


variable {r₁ r₂ : Award}



theorem Won.prior (h : Won J E v r₁) (old : r₁.issued q) :
    ∃ r₂, Won J E v r₂ ∧ r₂.hit=q ∧ (r₂.kind=.high → r₁.kind=.low) := by
  obtain ⟨S,w,t,i,j,d,e,rfl⟩ := h
  have z := old.1
  have y := old.2
  simp only [medal,decide_eq_true_eq] at y
  subst i
  obtain ⟨S₀,w₀,t₀,i₀,j₀,d₀,r,rfl,_⟩ := e.phase.prev e.granted.earlier
  refine ⟨_,⟨_,_,_,_,_,_,r,rfl⟩,?_,?_⟩
  · have u : (S₀.advance F t₀ j₀ d₀.plan).position t (0-1)=S₀.position t₀ j₀ :=
      advance_first
    dsimp only [medal] at z ⊢
    rw [u] at z
    omega
  intro k
  dsimp only [medal] at k ⊢
  split
  · rfl
  next g =>
    obtain ⟨_,f⟩ := e.granted.earlier_h g
    rw [ite_eq_left (no_follow f).1] at k
    contradiction

def terms (J : Dispatching F) (E : Ledger F)
    (v : Journal α M (Record D₀ M V b Aux) g.d) (fin : F.Final) (hv : Listed V) :
    Intervals (duration p) where
  wins := Won J E v
  later := Won.later
  duration := Won.short
  disjoint := Won.disjoint fin hv

  fromHit h a := by
    obtain ⟨r,u,e,_⟩ := Won.prior h a
    exact ⟨r,u,e⟩
  no_repeat h y k := by
    obtain ⟨r,u,e,b⟩ := Won.prior y k
    rw [Won.unique fin hv u h e] at b
    exact b

end Dossier
end
end GSH.Mixed.Cold

