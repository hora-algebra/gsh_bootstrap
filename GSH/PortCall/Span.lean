module

public import GSH.PortCall.VPort
public import GSH.Mixed.Late
public import GSH.Mixed.ShortGoal

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {A M V Aux : Type} {g : RawScale} {R : Raw A g}
    {C : Code A M} {s : GSH.Sites.Scale} {L n b : Nat}
    {p : Param} {U : GSH.Beacon.Tables p} {D : GSH.Beacon.Ports U n}
    {T : Action A M V}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {J : Dispatching F} {E : Ledger F}
    {a c z : PortRef A M V D b Aux g.d}
    {t t' x y v u : Incidence.Program A M V D b Aux g.d}
    {w : Journal A M (Record D M V b Aux) g.d}
    {i j k l m r q : Nat}
    {d : Bid p M V} {o : Ticket p M V}

open Journal Hot
namespace Dossier
variable {S S₁ : RegisterState A M V D b Aux g.d}

variable {v₀ v₁ v₂ : V}
  {X : RegisterState A M V D b Aux g.d}
  {m₀ : Mandate p M V}
  {base : Journal A M (Record D M V b Aux) g.d}



variable {P : Line}

theorem carried (on : Attend P i) (fewer : P.Fewer i m P.bound) :
    block P q≤block P i+m := by
  obtain ⟨p,k,z⟩ := on
  have upto := (P.fewer_iff (Nat.le_refl _)).mp fewer
  rw [block,block,P.visit z p,P.label_le,show k+1+m=k+m+1 by omega]
  have le := P.chart.strict_time (Nat.lt_succ_self (k+m)) (P.pick 0)
  rw [P.chart.step_add _ k m,z,Nat.succ_eq_add_one] at le
  omega

theorem past_end (closed : ¬P.pick i<P.bound) : block P q≤block P i := by
  apply Nat.le_of_not_gt
  intro e
  obtain ⟨_,yes⟩ := blocks_later e
  have lt := nextBlock e
  exact closed (Nat.lt_of_le_of_lt
    ((search _ _ i).least _ (Nat.le_of_lt lt) yes.1 yes.alive.2) yes.1)

theorem walks (count : Nat) (rank : Option (Rank p))
    (on : Attend P i)
    (yes : Pay.Goal.points P r i False q
      (match rank with | none => .orbit count | some x => .general count (x.val+1))) :
    q<P.bound ∧ block P i+count≤block P q := by
  obtain ⟨live,k,z⟩ := on
  cases rank with
  | none =>
    exact ⟨yes.1,Nat.le_of_eq (P.proceed z yes.2.2 yes.1).symm⟩
  | some x =>
    have before : P.chart.step i count<q := yes.2.before
    have active : q<P.bound := yes.2.alive
    have a := P.proceed z rfl (Nat.lt_trans before active)
    exact ⟨active,Nat.le_trans (Nat.le_of_eq a.symm) (P.label_mono (Nat.le_of_lt before))⟩

theorem capacity_large (p : Param) : p.L.d+1≤capacity p := by
  have := p.L.age
  have := p.L.window
  have := p.L.veryLong
  unfold capacity
  omega

theorem Live.visit (v : Attend P i) (points : (Pay.Goal.orbit m).points P r i False q) :
    block P q=block P i+m := by
  obtain ⟨_,_,z⟩ := v
  exact P.proceed z points.2.2 points.1


end Dossier
end
end GSH.Mixed.Cold

