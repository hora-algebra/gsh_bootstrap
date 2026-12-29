module

public import GSH.Mixed.StampShift

@[expose] public section

/-!
Appending the same new paid tags after a warm aperture keeps
the aperture valid. A paid tag on a zero step is never used as
evidence of an earlier visit. All marks in the common part are
strictly after the retained q.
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



variable {w' v' l : Journal α M (Record D₀ M V b Aux) g.d}

structure Stamps (q : Nat) (w w' : Journal α M (Record D₀ M V b Aux) g.d) : Prop where
  same : erase w=erase w'
  old : ∀ i, i≤q → (Paid w i ↔ Paid w' i)

namespace Stamps
variable (h : Stamps q w w')
include h

theorem bound (F : Almanac T R s C L (Record D₀ M V b Aux)) :
    (F.changed w).bound=(F.changed w').bound := by simp [Almanac.changed,route,h.same]

theorem cost (F : Almanac T R s C L (Record D₀ M V b Aux)) (i : Nat) :
    (F.changed w).clock s.δ i=(F.changed w').clock s.δ i := by
  simp only [Almanac.changed,Journal.cost,h.same]

theorem observed (live : q<(F.changed w).bound) :
    (F.changed w).Exposed (F.changed w') q := by
  unfold Almanac.changed at *
  rw [h.same] at live ⊢
  exact Journal.exposed ⟨live,live,fun _ _ => rfl,fun _ _ => rfl,fun _ => .inl rfl,rfl⟩ h.old

end Stamps

theorem Warm.stamp (e : Warm E q w v) (u : Stamps q w w') (z : Stamps q v v')
    (live : q<(F.changed w).bound)
    (later : ∀ i, q<i → (Paid w' i ↔ Paid v' i)) : Warm E q w' v' := by
  obtain ⟨r,b,early,a⟩ := e.link
  obtain ⟨t,rt,tq,h,y,x⟩ := b.overlap
  have k := u.observed live
  have pp : q<(F.changed v).bound := by rw [←h.common.stop];exact live
  have l := z.observed pp
  refine ⟨r,⟨t,rt,tq,⟨u.same.symm.trans (h.text.trans z.same),?_,?_⟩,?_,?_⟩,
    early,a.imp id ?_⟩
  · refine h.start.imp id ?_
    intro g
    exact ⟨(attended_same k tq).mp g.1,(attended_same l tq).mp g.2⟩
  · intro i hi
    by_cases a₀ : i≤q
    · exact (u.old _ a₀).symm.trans ((h.after _ hi).trans (z.old _ a₀))
    exact later i (by omega)
  · intro i ri it
    have iq := Nat.le_trans it tq
    exact (attended_same k iq).symm.trans ((y i ri it).trans (attended_same l iq))
  · intro i ri it
    have iq := Nat.le_trans it tq
    unfold block
    rw [←k.label (k.pick 0) iq,←l.label (l.pick 0) early,←l.label (l.pick 0) iq,
      ←k.label (k.pick 0) early]
    exact x i ri it
  rintro ⟨bound,d⟩
  rw [←u.cost,←u.cost]
  exact ⟨by unfold block;rw [←k.label (k.pick 0) early,
    ←k.label (k.pick 0) (Nat.le_refl _)];exact bound,d⟩

theorem Warm.patch
    (e : Warm E (headAt w) (attach w t) (attach v t))
    (len : headAt v=headAt w)
    (live : headAt w<(F.changed (attach w t)).bound)
    (same : erase l=t) :
    Warm E (headAt w) (w++l) (v++l) := by

  have ch (v' : Journal α M (Record D₀ M V b Aux) g.d)
      (p : headAt v'=headAt w) : Stamps (headAt w) (attach v' t) (v'++l) := by
    refine ⟨by simp only [attach,erase_add,same,returns],?_⟩
    intro i le
    have ok : i≤headAt v' := p ▸ le
    exact (full t).trans (past ok).symm
  apply e.stamp (ch w rfl) (ch v len) live
  intro i hi
  rw [future hi,future (show headAt v<i by omega),len]

end
end GSH.Mixed.Cold
