module

public import GSH.Mixed.Suffix

@[expose] public section

/-!
The effective fields used for comparison are regular in
the two marked cuts. No upper bound on the numerical index of
the second end or the number of interleaved zero steps is used.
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
  {a c z : PortRef α M V D₀ b Aux g.d}
  {i j k q r m : Nat}

open Almanac
namespace Ledger
variable (E : Ledger F)

open Journal
variable {t x y z : Incidence.Program α M V D₀ b Aux g.d}


variable (w : Journal α M (Record D₀ M V b Aux) g.d)

theorem signal_pos : Pos (E.signal w) :=
  FirstGap.regular.two (E.marked.onSuffix w)
    (fun k v => if k then v else Message.absent p)

theorem final_span : Span (fun t i j => E.untilAt w t i=j) := by
  apply (((E.signal_pos w).map Message.isSlot).left.two
    ((FirstGap.regular.right.two (E.arc_slot.onSuffix w) And).two Span.equal Prod.mk)
    (fun k v => if k then v.1 else v.2)).iff
  intro t i j _ _
  by_cases a : (E.signal w t i).isSlot
  · have f := E.isGap a
    rw [ite_eq_left a]
    rw [signal,ite_eq_left f] at a
    rw [untilAt,ite_eq_left f]
    constructor
    · rintro ⟨k,_,u⟩
      rw [u,local_point w k]
    · rintro rfl
      obtain ⟨k,e⟩ := E.settles (w:=w) f
      rw [untilAt,ite_eq_left f] at k e
      exact ⟨k,a,e.symm⟩
  rw [ite_eq_right a,E.straight a]

theorem late_span (m : Nat) : Span (fun t i j => E.beat w t i+m≤E.beat w t j) := by
  have e := F.recorded.regular
  have k := (F.recorded.blocks m).onSuffix w
  apply (k.two (Span.initial ((Arc.literal e).onSuffix w)).left
    (fun a b => a ∨ (¬b ∧ m=0))).iff
  intro t i j _ _
  by_cases b : permitted L (attach w t)
  · simp only [beat,b,ite_true,true_and,not_true_eq_false,false_and,or_false]
  simp only [beat,b,ite_false,false_and,not_false_eq_true,true_and,false_or,Nat.zero_add]
  omega

theorem near_span (m : Nat) : Span (fun t i j => E.beat w t j≤E.beat w t i+m) :=
  ((E.late_span w (m+1)).map Not).iff (fun _ _ _ _ _ => by omega)

theorem equal_span : Span (fun t i j => E.beat w t i=E.beat w t j) :=
  (E.near_span w 0).iff (fun t _ _ l _ => by
    have := E.steady w t l
    omega)

end Ledger
end
end GSH.Mixed.Cold
