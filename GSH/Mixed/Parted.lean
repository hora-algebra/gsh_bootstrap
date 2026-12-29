module

public import GSH.Mixed.RoadAim

@[expose] public section

/-! Reconciliation at the receiving entries. Independently
permitted scripts may have unrelated histories before a common
visit in the shared tail, with one initial collar of at most 1000
units of charged distance for epilogue effects. -/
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


structure Parted (F : Almanac T R s C L (Record D₀ M V b Aux))
    (w v : Journal α M (Record D₀ M V b Aux) g.d)
    (l l' r r' : Nat) : Prop where
  suffix : Late F (erase w) (erase v) l l'
  aligned : r+l'=r'+l
  first : (F.line (erase w)).clock s.δ l+1000*s.δ ≤ (F.line (erase w)).clock s.δ r
  second : (F.line (erase v)).clock s.δ l'+1000*s.δ ≤ (F.line (erase v)).clock s.δ r'
  prior : Attend (F.changed w) r
  other : Attend (F.changed v) r'
  payments : ∀ i, 0<i → (Paid w (r+i) ↔ Paid v (r'+i))


namespace Parted
variable (h : Parted F w v l l' r r')
include h


theorem symm : Parted F v w l' l r' r :=
  ⟨h.suffix.symm,h.aligned.symm,h.second,h.first,h.other,h.prior,fun _ a => (h.payments _ a).symm⟩

theorem ok : Almanac.permitted L w := h.suffix.old
theorem valid : Almanac.permitted L v := h.suffix.new

theorem wide : l+1000*s.δ≤r := by
  have := (F.measured _ h.ok).pos
  have := h.first
  rcases Nat.le_total l r with k|k
  · have := (F.line (erase w)).at_most s.δ k
    omega
  have := (F.line (erase w)).ordered s.δ k
  omega

theorem far (e : r≤i) :
    (F.line (erase w)).clock s.δ l+1000*s.δ ≤ (F.line (erase w)).clock s.δ i :=
  Nat.le_trans h.first ((F.line (erase w)).ordered _ e)

theorem map (eq : i+r'=i'+r) : i+l'=i'+l := by have := h.aligned;omega

theorem stop : (F.changed w).bound+r'=(F.changed v).bound+r := by
  have a : (F.changed w).bound+l'=(F.changed v).bound+l := h.suffix.stop
  have := h.aligned
  omega

theorem size : headAt w+r'=headAt v+r := by
  have e := h.suffix.size
  rw [erase_head,erase_head] at e
  have := h.aligned
  omega

theorem road : Road (F.line (erase w)) (F.line (erase v)) r r' :=
  h.suffix.road h.aligned (by have := h.wide;omega) (Nat.le_of_lt h.prior.1)

theorem routes : Routes (F.changed w) (F.changed v) r r' :=
  h.road.routes h.prior h.other h.payments

theorem live (lo : r≤i) (eq : i+r'=i'+r) :
    Alive (F.changed w) i ↔ Alive (F.changed v) i' := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lo
  rw [show i'=r'+k by omega]
  exact h.road.live k

theorem attend (lo : r≤i) (eq : i+r'=i'+r) :
    Attend (F.changed w) i ↔ Attend (F.changed v) i' :=
  ⟨h.routes.move lo eq,h.symm.routes.move (by omega) eq.symm⟩

theorem offset (lo : r≤i) (le : r≤j) (eq : i+r'=i'+r) (eq' : j+r'=j'+r) :
    block (F.changed w) i+block (F.changed v) j' =
      block (F.changed v) i'+block (F.changed w) j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lo
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [show i'=r'+k by omega,show j'=r'+m by omega]
  exact h.routes.offset k m

theorem tighten (lo : r≤i) (eq : i+r'=i'+r) (a : Attend (F.changed w) i) :
    Parted F w v l l' i i' := by
  refine ⟨h.suffix,h.map eq,h.far lo,h.symm.far (by omega),a,(h.attend lo eq).mp a,?_⟩
  intro j pos
  have e := h.payments (i-r+j) (by omega)
  rwa [show r+(i-r+j)=i+j by omega,show r'+(i-r+j)=i'+j by omega] at e


end Parted
end
end GSH.Mixed.Cold
