module

public import GSH.Mixed.HHGranted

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


theorem _root_.GSH.Mixed.Cold.Late.fullAfter
    (h : Late F t t' l l') (eq : i+l'=i'+l) (pos : l<i) :
    t.drop (index t i)=t'.drop (index t' i') := by
  obtain ⟨a,b,c,rfl,rfl,rfl,rfl,_⟩ := h
  rw [index_later pos,index_later (by omega),←List.drop_drop,List.drop_left,
    ←List.drop_drop,List.drop_left,show i-headAt a=i'-headAt b by omega]

theorem drop_at (cut : Canonical (erase S.past)) (e : FirstGap t i) :
    (erase (S.script t)).drop (index (erase (S.script t)) (S.position t i))=t.drop i := by
  have k := boundary_index cut e
  rw [erase_head] at k
  simp only [script,attach,erase_add,returns,position,point,k,←List.drop_drop,List.drop_left]

theorem slice_at (cut : Canonical (erase S.past)) (e : FirstGap t i) (e' : FirstGap t j) :
    between (erase (S.script t)) (S.position t i) (S.position t j)=(t.take j).drop i := by
  have k := boundary_cut cut e e'
  rw [erase_head] at k
  simp only [script,attach,erase_add,returns,position,point,k]

theorem residual
    (h : Late F (erase (S.script t)) (erase (S₁.script t')) l l')
    (left : Canonical (erase S.past)) (right : Canonical (erase S₁.past))
    (e : FirstGap t i) (e' : FirstGap t' i')
    (eq : S.position t i+l'=S₁.position t' i'+l)
    (pos : l<S.position t i) :
    t.drop i=t'.drop i' := by
  rw [←drop_at left e,←drop_at right e']
  exact h.fullAfter eq pos

theorem consumption (c : Canonical (erase S.past))
    (cut : Canonical x) (e : FirstGap (x++t) i) :
    between (erase (S.script (x++t))) (S.held x) (S.position (x++t) i)=
      t.take (i-x.length) := by
  rw [←at_held S x t,slice_at c ((FirstGap.split _ _).mpr cut) e,
    List.drop_take,List.drop_left]


end Dossier
end
end GSH.Mixed.Cold

