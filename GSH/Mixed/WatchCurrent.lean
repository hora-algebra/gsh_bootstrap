module

public import GSH.Mixed.Watch

@[expose] public section

/-! Stability of the conservative opening and all its past tests. -/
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

variable {o : Ticket p M V} {d₁ : Bid p M V} {e : EarlierOrder p M V}
    {θ : StoredOrder p M V} {role : Control.Role} {origin close anchor hit : Nat}
    {B₁ : Booklet p β D V}

variable {Θ η cut₀ key key₁ x₀ y₀ i₀ rank length₀ : Nat}

namespace Watch
variable (dₓ : Watch J E w u r q role i j k cut₀ o) (h : SmoothSite F r w v q)
include dₓ h

theorem opening (op : Operative J E) :
    E.announce w i=E.announce v i ∧ E.closeAt w i=E.closeAt v i ∧ E.closeAt w i<q := by
  have e := dₓ.waited
  exact E.smooth_message h op.prompt op.voice op.tuned dₓ.past (by omega)

theorem approved (op : Operative J E)
    (reserve : Archive.allows E u.past w r i m₀) : Archive.allows E u.past v r i m₀ := by
  have early := dₓ.waited
  have := E.first
  have e : i≤q := Nat.le_trans dₓ.early dₓ.anchor
  refine ⟨?_,?_⟩
  · rw [←h.same_block e,←h.same_block (Nat.le_trans dₓ.past e)]
    exact reserve.1
  intro m after before a row
  have b : m≤q := Nat.le_trans (Nat.le_of_lt before) e
  have : block (F.changed w) m≤block (F.changed w) i := (F.changed w).label_mono (Nat.le_of_lt before)
  have previous := (h.looks op.prompt op.voice after (by omega) a).mpr row
  rw [←h.same_block e,←h.same_block b]
  exact reserve.2 m after before a previous

theorem proposal (op : Operative J E) : Notice.current J E v u r role i j k o := by
  rcases dₓ.issue with yes|⟨role',close',permit,call⟩
  · exact .inl yes
  have n := dₓ.opening h op
  have := dₓ.waited
  have := E.first
  exact .inr ⟨n.1 ▸ role',n.2.1.symm.trans close',
    n.1 ▸ dₓ.approved h op permit,
    h.through op.law op.prompt dₓ.past (by omega) dₓ.early dₓ.anchor call⟩

theorem omitted (op : Operative J E) : Notice.quiet E v r role i := by
  intro visit a c after own left right
  have late := dₓ.waited
  have e : i≤q := Nat.le_trans dₓ.early dₓ.anchor
  have := E.first
  have := E.wait
  rw [h.same_block e,h.same_block (Nat.le_refl _)] at late
  have endc := h.symm.resolved own after (by omega)
  have start := Nat.le_of_lt (Nat.lt_of_le_of_lt own.order endc)
  apply mt ((h.symm.qualified (m:=E.radius) op.tuned after (by omega) (by omega)).mp)
  apply dₓ.clear visit a c after (h.symm.owns own after (by omega))
  · rwa [h.same_block start,h.same_block e]
  rwa [h.same_block e,h.same_block (Nat.le_of_lt endc)]



end Watch
end
end GSH.Mixed.Cold
