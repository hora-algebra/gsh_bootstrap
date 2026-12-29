module

public import GSH.Mixed.BlockLoad

@[expose] public section

/-!
Accumulate each block's high forecast and all earlier raw low
forecasts on the actual history. In particular a provisional
U contributes even if a possible later mate straddles the new
checkpoint.
-/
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
namespace Archive


def looks (E : Ledger F) (w : Journal α M (Record D₀ M V b Aux) g.d)
    (i : Nat) (d : Beacon.Past p) : Prop :=
  (Attend (F.changed w) i ∧ d=E.voice.row (erase w) i) ∨
  (∃ a : PortRef α M V D₀ b Aux g.d, a.Known L (erase w) ∧ a.output=i ∧ d=a.norm.row)

def batch (E : Ledger F) (w : Journal α M (Record D₀ M V b Aux) g.d)
    (r q : Nat) : History p :=
  fun e d => ∃ i, r≤i ∧ i<q ∧ block (F.changed w) i+e=block (F.changed w) q ∧
    looks E w i d

theorem single {P : Line} (k : Nat) : Mix.Small (fun i => Attend P i ∧ block P i=k) 1 := by
  apply Mix.Small.unique
  rintro i j ⟨a,b⟩ ⟨c,d⟩
  rcases Nat.lt_trichotomy i j with l|e|l
  · have := before_visit c l
    omega
  · exact e
  have := before_visit a l
  omega

theorem fits (ok : Almanac.permitted L w) (live : Attend (F.changed w) q) :
    Fits (batch E w r q) (block (F.changed w) q-block (F.changed w) r) := by
  constructor

  · rintro e d ⟨i,after,early,eq,_⟩
    have : block (F.changed w) r≤block (F.changed w) i := (F.changed w).label_mono after
    have := before_visit live early
    omega
  intro e
  let j := block (F.changed w) q-e
  have a := (single (P:=F.changed w) j).image (E.voice.row (erase w))
  have b := (allowance ok live j).image (fun a => a.norm.row)
  apply ((a.or b).mono (by decide)).implies
  rintro d ⟨i,_,early,eq,⟨u,rfl⟩|⟨a,v,rfl,rfl⟩⟩
  · exact .inl ⟨i,⟨u,by unfold j;omega⟩,rfl⟩
  exact .inr ⟨a,⟨v,early,by unfold j;omega⟩,rfl⟩

abbrev Captured (E : Ledger F) (h : Replacement p)
    (w : Journal α M (Record D₀ M V b Aux) g.d)
    (r q : Nat) (v : Replacement p) :=
  Copied h r q (batch E w r q) (block (F.changed w) q-block (F.changed w) r) v

theorem capture (ok : Almanac.permitted L w) (live : Attend (F.changed w) q)
    (E : Ledger F) (h : Replacement p) (r : Nat) (ρ : Recent p) :
    ∃ v, Captured E h w r q v ∧ v.recent=ρ :=
  prepare (fits ok live) h r q ρ

end Archive
end
end GSH.Mixed.Cold
