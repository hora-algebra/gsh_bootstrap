module

public import GSH.Mixed.MovedArchive
public import GSH.Bidding.Size

@[expose] public section

/-!
There are at most seven earlier unfiltered low closings in
one ledger block before a true visit. Truncating a step at a
synthetic or actual paid site only shortens its measured cost.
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



theorem step_cost (ok : Almanac.permitted L w)
    (live : i<(F.changed w).bound) :
    (F.changed w).clock s.δ ((F.changed w).next i)
      ≤(F.changed w).clock s.δ i+100*s.δ := by
  let A := F.changed w
  have metric := F.measured _ ok
  have ord : A.next i ≤ A.ordinary i := by
    rw [Line.next,ite_eq_left live]; exact Nat.min_le_left _ _
  have a := A.ordered s.δ ord
  have b : A.clock s.δ (A.ordinary i) ≤ A.clock s.δ (A.probe i+A.delay)+40*s.δ :=
    A.wait_cost s.δ _
  have c : A.clock s.δ (A.probe i) ≤ A.clock s.δ (A.theta i)+40*s.δ :=
    A.wait_cost s.δ _
  have d := A.at_most s.δ (x:=i) (y:=A.theta i) (Nat.le_of_lt (A.ahead i))
  have e := A.at_most s.δ (x:=A.probe i) (y:=A.probe i+A.delay) (by omega)
  have f : A.theta i≤i+2*s.δ := metric.front i
  have g : A.delay=5*s.δ := metric.delay
  change A.clock _ (A.next _)≤A.clock _ _+_
  omega

theorem before_visit {P : Line} (live : Attend P q) (early : i<q) :
    block P i<block P q := by
  obtain ⟨u,l,rfl⟩ := attend_iff.mp live
  rw [turn_block l]
  exact Nat.lt_succ_of_le (P.label_le.mpr (Nat.le_trans (Nat.min_le_left _ _) early))

theorem block_cost (ok : Almanac.permitted L w) (live : Attend (F.changed w) q)
    (early : i<q) (same : block (F.changed w) i=k) :
    Beacon.distance ((F.changed w).clock s.δ (Turn (F.changed w) k))
      ((F.changed w).clock s.δ i) (3*(40*s.δ)) := by
  let A := F.changed w
  have x := nextBlock (before_visit live early)
  rw [same] at x
  have a : A.clock s.δ i≤A.clock s.δ (Turn A k) := A.ordered _ (Nat.le_of_lt x)
  refine ⟨?_,Nat.le_trans a (Nat.le_add_right _ _)⟩
  change A.clock s.δ (Turn A k)≤A.clock s.δ i+_
  cases k with
  | zero =>
    have b : A.clock s.δ (Turn A 0)≤A.clock s.δ 0+40*s.δ := A.wait_cost _ 0
    have c := A.ordered s.δ (Nat.zero_le i)
    omega
  | succ k =>
    have l : k<block A i := Nat.lt_of_lt_of_eq (Nat.lt_succ_self k) same.symm
    obtain ⟨u,v⟩ := blocks_later l
    have b := A.ordered s.δ u
    have c := step_cost (F:=F) ok v.1

    change A.clock s.δ (Turn A (k+1))≤A.clock s.δ (Turn A k)+100*s.δ at c
    change A.clock s.δ (Turn A k)≤A.clock s.δ i at b
    omega

def Earlier (F : Almanac T R s C L (Record D₀ M V b Aux))
    (w : Journal α M (Record D₀ M V b Aux) g.d)
    (q k : Nat) (a : PortRef α M V D₀ b Aux g.d) :=
  a.Known L (erase w) ∧ a.output<q ∧ block (F.changed w) a.output=k

theorem Earlier.liveSlot (x : Earlier F w q k a) (live : Attend (F.changed w) q) :
    GSH.Bidding.liveSlot F (erase w) a :=
  ⟨x.1,Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.sub_le _ _) x.2.1) live.1⟩

theorem allowance (ok : Almanac.permitted L w) (live : Attend (F.changed w) q)
    (k : Nat) : Mix.Small (Earlier F w q k) 7 := by
  have := F.space.facts
  refine GSH.Bidding.packing (i:=(F.changed w).clock s.δ (Turn (F.changed w) k))
      (r:=3) (d:=40*s.δ)
      (fun a => GSH.Bidding.bill F (erase w) a.output) (by omega) ?_ ?_
  · intro a x
    have h := block_cost ok live ((x.1.by_visit ok live).mp x.2.1)
      ((x.1.label F ok).trans x.2.2)
    unfold GSH.Bidding.bill
    simpa only [PortRef.atSlot,Almanac.changed,Journal.cost] using h

  intro a c u v ne
  rcases Nat.lt_trichotomy a.output c.output with l|e|l
  · exact .inl (GSH.Bidding.apart ok (u.liveSlot live) (v.liveSlot live) l)
  · exact (ne (u.1.same v.1 F.length_pos e)).elim
  exact .inr (GSH.Bidding.apart ok (v.liveSlot live) (u.liveSlot live) l)

end Archive
end
end GSH.Mixed.Cold
