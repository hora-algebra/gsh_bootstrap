module

public import GSH.Mixed.Geom.RangeAge

@[expose] public section

/-! A common opening interval and the endpoint test are
phrased on the genuinely marked journal. -/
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


variable {a z h t₀ i' j' y₀ : Nat}
    {w' : Journal α M (Record D₀ M V b Aux) g.d}
    {l right : Incidence.Program α M V D₀ b Aux g.d}
    {d₁ : Bid p M V} {fin : F.Final} {hv : Listed V}


structure VRegion (E : Ledger F)
    (v : Journal α M (Record D₀ M V b Aux) g.d) (a i : Nat) : Prop where
  reserve : 100*(p.L.k+1)+3000≤p.L.d
  earlier : p.hist<i
  costs : CorridorCost.Band (F.line (erase v)) v s.δ a p.L.d i (vWindow E)

namespace VRegion
variable (zone : VRegion E v a i)
include zone

theorem width : i+vWindow E<block (F.changed v) (vCap F v a) :=
  zone.costs.width

theorem charged (order : i≤j) :
    (F.line (erase v)).clock s.δ a+p.L.d*s.δ≤
      (F.line (erase v)).clock s.δ (Turn (F.changed v) j) :=
  Nat.le_trans zone.costs.low (CorridorCost.mono order)

theorem residual (bound : j≤i+vWindow E) :
    (F.line (erase v)).clock s.δ (Turn (F.changed v) j)+(100*(p.L.k+1)+3000)*s.δ<
      (F.line (erase v)).clock s.δ (vCap F v a) :=
  Nat.lt_of_le_of_lt (Nat.add_le_add (CorridorCost.mono bound)
    (Nat.mul_le_mul_right _ zone.reserve)) zone.costs.high

theorem room (bound : j≤i+vWindow E) : j<count (F.changed v) :=
  Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt bound zone.width) (Line.last ..)

theorem finish (loc : Located J E v (Turn (F.changed v) j) S w x)
    (order : i≤j) (bound : j<block (F.changed v) (vCap F v a))
    (no : ¬(terms J E v fin hv).laterPay (j+1) (block (F.changed v) (vCap F v a)-1))
    (ok : CleanVisit J E v (Turn (F.changed v) j))
    (good : x=[] ∨ (j≤i+vWindow E ∧
      Matured J E S (x++rest v (Turn (F.changed v) j)) x.length)) :
    VSlot J E v (Turn (F.changed v) j) S w x a := by
  have now := (F.changed v).lt_label.mp bound
  have tick := turn_block (P:=F.changed v) (i:=j) (Journal.live.mpr now.2)
  refine ⟨loc,⟨now.2,j,rfl⟩,now.1,zone.charged order,by
    have := zone.earlier
    omega,ok _ _ _ loc,?_⟩
  intro l r b bill early
  refine ⟨loc.overshoots tick no bill,?_⟩
  rcases good with blank|⟨narrow,safe⟩
  · exact Or.inl ⟨blank,by rw [blank,List.length_nil] at early;omega⟩
  exact Or.inr ⟨safe bill early,zone.residual narrow⟩

end VRegion

end Dossier
end
end GSH.Mixed.Cold
