module

public import GSH.Mixed.Coupled

@[expose] public section

/-!
A common operative window ending at a potential checkpoint.
Block depth suffices for the raw weak tests. Cost depth ensures
that an apparent ordinary predecessor in a pilot question is
also inside that common window.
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



/-- Tags are administrative. In the initial part of the shared window
only the resulting visits matter. Their relative block numbers and all
lookups at these visits must match. From a later visit z the tags
themselves agree, including across any common future insertions. -/
structure CommonWindow (F : Almanac T R s C L (Record D₀ M V b Aux)) (r q : Nat)
    (w v : Journal α M (Record D₀ M V b Aux) g.d) : Prop where
  overlap : ∃ z, r≤z ∧ z≤q ∧ Coupled F z w v ∧
    (∀ i, r≤i → i≤z → (Attend (F.changed w) i ↔ Attend (F.changed v) i)) ∧
    (∀ i, r≤i → i≤z → block (F.changed w) i+block (F.changed v) r=
      block (F.changed v) i+block (F.changed w) r)

namespace CommonWindow
variable (h : CommonWindow F r q w v)
include h

theorem finalPart : ∃ z, Coupled F z w v ∧ z≤q :=
  let ⟨z,_,b,c,_⟩ := h.overlap
  ⟨z,c,b⟩

theorem symm : CommonWindow F r q v w := by
  obtain ⟨z,a,b,c,g,k⟩ := h.overlap
  exact ⟨z,a,b,c.symm,fun _ u l => (g _ u l).symm,fun _ u l => (k _ u l).symm⟩

theorem shift (u : q≤i) : CommonWindow F r i w v := by
  obtain ⟨z,a,b,c⟩ := h.overlap
  exact ⟨z,a,Nat.le_trans b u,c⟩

theorem cost (δ i : Nat) : (F.changed w).clock δ i=(F.changed v).clock δ i :=
  let ⟨_,c,_⟩ := h.finalPart
  c.cost δ i

theorem attend (u : r≤i) : Attend (F.changed w) i ↔ Attend (F.changed v) i := by
  obtain ⟨z,_,_,c,g,_⟩ := h.overlap
  rcases Nat.le_total i z with l|l
  · exact g _ u l
  exact c.attend l

theorem count (u : r≤i) : block (F.changed w) i+block (F.changed v) r=
    block (F.changed v) i+block (F.changed w) r := by
  obtain ⟨z,a,_,c,_,k⟩ := h.overlap
  rcases Nat.le_total i z with l|l
  · exact k _ u l
  have := k z a (Nat.le_refl _)
  have := c.count l
  omega

theorem near (u : r≤i) (a : r≤j) (m : Nat) :
    block (F.changed w) i≤block (F.changed w) j+m ↔
      block (F.changed v) i≤block (F.changed v) j+m := by
  have := h.count u
  have := h.count a
  omega

omit h in
theorem from_coupled (u : r≤q) (c : Coupled F r w v) : CommonWindow F r q w v :=
  ⟨r,Nat.le_refl _,u,c,fun _ l _ => c.attend l,fun _ l _ => c.count l⟩

end CommonWindow

structure Warm (E : Ledger F) (q : Nat)
    (w v : Journal α M (Record D₀ M V b Aux) g.d) : Prop where
  link : ∃ r, CommonWindow F r q w v ∧ r≤q ∧
    (r=0 ∨ block (F.changed w) r + E.radius+1≤block (F.changed w) q ∧
      (F.changed w).clock s.δ r+101*s.δ≤(F.changed w).clock s.δ q)

namespace Warm
variable (h : Warm E q w v)
include h

theorem shared : ∃ r, Coupled F r w v ∧ r≤q :=
  let ⟨_,h,_⟩ := h.link
  h.finalPart

theorem text : erase w=erase v :=
  let ⟨_,h,_⟩ := h.shared
  h.text

theorem symm : Warm E q v w := by
  obtain ⟨r,s,e,l⟩ := h.link
  refine ⟨r,s.symm,e,l.imp id ?_⟩
  rintro ⟨a,b⟩
  rw [←s.cost,←s.cost]
  exact ⟨by have := s.count e;omega,b⟩

theorem shift (a : q≤i) : Warm E i w v := by
  obtain ⟨r,h,e,l⟩ := h.link
  refine ⟨r,h.shift a,Nat.le_trans e a,l.imp id ?_⟩
  rintro ⟨b,c⟩

  exact ⟨Nat.le_trans b ((F.changed w).label_mono a),
    Nat.le_trans c ((F.changed w).ordered _ a)⟩

theorem spent (early : q≤i) (near : m≤E.radius) :
    block (F.changed w) i≤block (F.changed w) j+m ↔
    block (F.changed v) i≤block (F.changed v) j+m := by
  obtain ⟨r,h,e,l⟩ := h.link
  by_cases a : r≤j
  · exact h.near (Nat.le_trans e early) a m
  have b := l.resolve_left (by omega)
  have le : j≤r := by omega
  have c : block (F.changed w) j≤block (F.changed w) r := (F.changed w).label_mono le
  have d : block (F.changed v) j≤block (F.changed v) r := (F.changed v).label_mono le
  have x : block (F.changed w) q≤block (F.changed w) i := (F.changed w).label_mono early
  have := h.count (Nat.le_trans e early)
  omega

theorem near_visit (early : q≤i) (near : m≤E.radius)
    (small : block (F.changed w) i≤block (F.changed w) j+m) :
    Attend (F.changed w) j ↔ Attend (F.changed v) j := by
  obtain ⟨r,h,e,l⟩ := h.link
  apply h.attend
  apply Nat.le_of_not_gt
  intro bad
  have b := l.resolve_left (by omega)
  have c : block (F.changed w) j≤block (F.changed w) r :=
    (F.changed w).label_mono (Nat.le_of_lt bad)
  have x : block (F.changed w) q≤block (F.changed w) i := (F.changed w).label_mono early
  omega

theorem offset (a : q≤i) (b : q≤j) :
    block (F.changed w) i+block (F.changed v) j=
    block (F.changed v) i+block (F.changed w) j :=
  let ⟨_,h,l⟩ := h.shared
  h.offset (Nat.le_trans l a) (Nat.le_trans l b)

theorem attend (a : q≤i) : Attend (F.changed w) i ↔ Attend (F.changed v) i :=
  let ⟨_,h,l⟩ := h.shared
  h.attend (Nat.le_trans l a)

theorem coupled (a : Attend (F.changed w) q) : Coupled F q w v :=
  let ⟨_,h,l⟩ := h.shared
  h.shorten l a

theorem previous (a₀ : q≤a.output) :
    F.Previous E.radius w a c → F.Previous E.radius v a c := by
  intro l z k e d
  rw [←h.text] at k
  exact l z k e ((h.spent a₀ (Nat.le_refl _)).mpr d)

theorem following (c₀ : q≤c.output) :
    F.Following E.radius w a c → F.Following E.radius v a c := by
  intro l z k e d
  rw [←h.text] at k
  have x := h.offset c₀ (Nat.le_trans c₀ (Nat.le_of_lt e))
  exact l z k e (by omega)

end Warm
end
end GSH.Mixed.Cold
