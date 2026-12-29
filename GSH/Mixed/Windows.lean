module

public import GSH.Mixed.Predecessor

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



theorem Crossing.separate (h : Crossing J E v S w t i j d₀)
    (h₁ : Crossing J E v S₁ w' t' i' j' d₁)
    (fin : F.Final) (hv : Listed V) (order : S.first≤S₁.first) :
    medal F v S t i j d₀=medal F v S₁ t' i' j' d₁ ∨
      2*(medal F v S t i j d₀).hit≤(medal F v S₁ t' i' j' d₁).born := by
  by_cases l : S₁.first<S.position t j
  · obtain ⟨rfl,rfl⟩ := Arrived.no_gap fin hv h.phase.reached h₁.phase.reached
      (h.phase.text.symm.trans h₁.phase.text) order l h.quiet
    obtain ⟨rfl,rfl,rfl⟩ := h.due.unique h₁.due
    exact Or.inl rfl
  have f : S.position t j≤S₁.position t' (i'-1) :=
    Nat.le_trans (Nat.le_of_not_gt l) (Nat.le_add_right _ _)
  have e : block (F.changed v) (S.position t j)≤block (F.changed v) (S₁.position t' (i'-1)) :=
    Line.label_mono _ f
  right
  dsimp only [medal]
  omega

theorem Won.later (h : Won J E v r₁) : r₁.born<2*r₁.hit := by
  obtain ⟨_,_,_,_,_,_,e,rfl⟩ := h
  exact e.later

theorem Won.short (h : Won J E v r₁) : r₁.hit≤r₁.born/2+duration p := by
  obtain ⟨_,_,_,_,_,_,e,rfl⟩ := h
  have := e.phase.duration e.due e.ordinary
  dsimp only [medal]
  omega

theorem Won.disjoint (fin : F.Final) (hv : Listed V)
    (h : Won J E v r₁) (k : Won J E v r₂) :
    r₁=r₂ ∨ 2*r₁.hit≤r₂.born ∨ 2*r₂.hit≤r₁.born := by
  obtain ⟨S,_,_,_,_,_,a,rfl⟩ := h
  obtain ⟨S₁,_,_,_,_,_,b,rfl⟩ := k
  rcases Nat.le_total S.first S₁.first with l|r
  · exact (a.separate b fin hv l).elim Or.inl (Or.inr ∘ Or.inl)
  exact (b.separate a fin hv r).elim (Or.inl ∘ Eq.symm) (Or.inr ∘ Or.inr)

theorem Won.unique (fin : F.Final) (hv : Listed V) (h : Won J E v r₁)
    (k : Won J E v r₂) (e : r₁.hit=r₂.hit) : r₁=r₂ := by
  have := h.later
  have := k.later
  rcases h.disjoint fin hv k with yes|u|u
  · exact yes
  · omega
  omega

end Dossier
end
end GSH.Mixed.Cold

