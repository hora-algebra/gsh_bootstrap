module

public import GSH.Mixed.PriorRows

@[expose] public section

/-!
Exact past tests on the occupied canonical letters of a real
ledger. Unlike slots use the closing row at the closing time,
including cases in which that time is the query itself.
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


theorem hidden {K Y V : Type} {p : Param} {B : Booklet p K Y V} {A : FrameTimes} :
    ¬B.Hidden A (j+1) (i+1) ↔
      ((B.notice (j+1)).isSlot ↔ (B.notice (i+1)).isSlot) ∨
      B.clock (B.notice (j+1)).last+A.near<B.clock (i+1) := by
  by_cases a : (B.notice (j+1)).isSlot <;> by_cases b : (B.notice (i+1)).isSlot <;>
    simp [Booklet.Hidden,a,b]

theorem settled (typed : Typed E) (h : FirstGap t j) (ok : Almanac.permitted L (attach w t))
    (on : (E.signal w t j).present) :
    looks E (attach w t) (point w t (E.untilAt w t j)) (E.signal w t j).row ∧
      ((E.signal w t j).isSlot ↔
        slotRole (E.signal w t j).row.kind) ∧
      (E.signal w t j).life=capacity p := by
  rw [(E.settles h).2]
  rw [Ledger.signal,ite_eq_left h] at on ⊢
  by_cases low : (E.announce (attach w t) (point w t j)).isSlot
  · obtain ⟨_,_,u⟩ := E.slot.mp low
    obtain ⟨a,c,own,eq,_⟩ := PortRef.Owned.spots u
    rw [←eq,(E.low_at ok own).1,(E.low_at ok own).2]

    exact ⟨.inr ⟨c,own.end_known,rfl,rfl⟩,iff_of_true trivial (low_role c.norm),rfl⟩
  have hi := ((E.visit low).mp on).2
  rw [E.plain low,E.high_at ok hi]
  exact ⟨.inl ⟨hi,rfl⟩,iff_of_false id (typed _ _),rfl⟩

theorem heard (h : ((S.sample J E t).notice (j+1)).present) : FirstGap t j := by
  change (E.signal S.past t j).present at h
  apply Classical.byContradiction
  intro no
  rw [Ledger.signal,ite_eq_right no] at h
  exact False.elim h

theorem query (h : FirstGap t i) :
    (S.sample J E t).notice (i+1)=
    (E.announce (S.script t) (S.position t i)).notice (E.untilAt S.past t i+1) := by
  change (E.signal S.past t i).notice _=_
  rw [Ledger.signal,ite_eq_left h];rfl

theorem time (ok : Almanac.permitted L (S.script t)) (J : Dispatching F)
    (E : Ledger F) (i : Nat) :
    (S.sample J E t).clock (i+1)=block (F.changed (S.script t)) (S.position t i) := by
  exact E.beat_ok ok _

theorem settled_visible (typed : Typed E) (ok : Almanac.permitted L (S.script t))
    (h : FirstGap t i) (on : ((S.sample J E t).notice (j+1)).present)
    (due : allows E S.start.past (S.script t) S.first (S.position t i)
      (E.announce (S.script t) (S.position t i))) :
    ¬(S.sample J E t).PastRefusal E.times U (i+1) (j+1) := by
  rintro ⟨e,g,l,sign⟩
  let u := E.untilAt S.past t j
  change u+1<i+1 at e
  obtain ⟨x,y,z⟩ := settled typed (heard on) (w:=S.past) ok on
  have ahead : S.position t u<S.position t i := point_strict S.past h (by omega)
  have good := due.2 _ (bounds _ _ _).1 ahead _ x
  have dis := hidden.mp g
  rw [query h] at dis
  change (_ ↔ (E.announce (S.script t) (S.position t i)).isSlot) ∨
    (S.sample J E t).clock (u+1)+_<(S.sample J E t).clock (i+1) at dis
  rw [time ok,time ok] at dis
  change ¬ (S.sample J E t).clock (u+1)+(E.signal S.past t j).life<
    (S.sample J E t).clock (i+1) at l

  rw [time ok,time ok,z] at l
  unfold Booklet.sign at sign
  rw [query h] at sign
  exact good (Nat.le_of_not_gt l) (dis.imp (fun m => y.symm.trans m) id) sign

end Archive
end
end GSH.Mixed.Cold
