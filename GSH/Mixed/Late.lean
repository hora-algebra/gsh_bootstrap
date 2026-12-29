module

public import GSH.Mixed.Linked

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

variable {o : Ticket p M V}



theorem pick_count (P : Line) (i : Nat) : block P (portPost P i)≤block P i+1 := by
  rw [portPost]
  split
  · apply Nat.le_of_not_gt
    intro e
    obtain ⟨l,h⟩ := blocks_later e
    have lo : i<P.chart.step (P.pick 0) (block P i) :=
      nextBlock (Nat.lt_trans (Nat.lt_succ_self _) e)
    have f := (blocks_later (Nat.lt_trans (Nat.lt_succ_self _) e)).2
    have v : P.pick i≤P.chart.step (P.pick 0) (block P i) :=
      (search _ _ _).least _ (Nat.le_of_lt lo) f.1 f.alive.2
    exact Nat.not_le_of_gt (P.chart.strict_time (Nat.lt_succ_self _) _)
      (Nat.le_trans l v)
  omega

theorem low_early (ok : Almanac.permitted L w) (ready : Cold.Pending w r)
    (le : r≤i) (m : J.low w i j=some o) :
    block (F.changed w) j≤block (F.changed w) i+1000 := by
  obtain ⟨a,c,h,rfl⟩ := Dispatching.low_valid m
  rw [J.low_own h] at m
  split at m
  · contradiction
  split at m
  · have b := ((Almanac.v_spec h).mp (Almanac.v_valid m)).2
    subst j
    have v := h.span F ok ready le
    exact Nat.le_trans (pick_count (F.changed w) c.output) (by omega)
  exact (Almanac.u_valid m).2.1

theorem all_early (ok : Almanac.permitted L w) (ready : Cold.Pending w r)
    (le : r≤i) (m : J.all w i j=some o) :
    block (F.changed w) j≤block (F.changed w) i+1000 := by
  rw [Dispatching.all] at m
  split at m
  · obtain ⟨a,u,rank,d,_⟩ := Almanac.h_valid.mp m
    have r : (F.changed w).next i=j :=
      ((ready.after _).successor le).trans u
    have lt : j<(F.changed w).bound := (rank_valid.mp d).2.1.live
    obtain ⟨z,b⟩ := a.2
    have e : block (F.changed w) j=block (F.changed w) i+1 :=
      Line.proceed _ b (show (F.changed w).chart.step i 1=j from r) lt
    omega
  exact low_early ok ready le m

theorem drawn_early (ok : Almanac.permitted L (S.script t))
    (k : (J.pages E S.past S.start).draw t i j=some o) :
    E.beat S.past t j≤E.beat S.past t (i-1)+1000 := by
  rw [beat_read E ok,beat_read E ok]
  cases i with
  | zero =>
    obtain rfl := (Dispatching.ordered_base.mp k).1
    exact Nat.le_add_right _ 1000
  | succ i =>
    have h : Cold.Pending (S.script t) S.first := by
      intro z u
      rw [script,attach,full]
      exact fun p => Nat.not_le_of_gt u p.bounds.2
    exact all_early ok h (bounds _ _ _).1 (Dispatching.ordered_slot.mp k).2.2.2.2

end Dossier
end
end GSH.Mixed.Cold

