module

public import GSH.PortCall.Completion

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


variable {name : HName p}

theorem high_delay (ok : Almanac.permitted L (S.script t))
    (early : S.first≤r) (attend : Attend (F.changed (S.script t)) r)
    (yes : name.goal.points (F.line (erase (S.script t))) s.δ r False q) :
    block (F.changed (S.script t)) q ≤
      block (F.changed (S.script t)) r + name.count.val + 401 := by
  let Q := F.changed (S.script t)
  have a : name.goal.points Q s.δ r False q :=
    (current_goal early _).mpr yes
  rw [HName.goal] at a
  cases x : name.rank with
  | none =>
    rw [x] at a
    have eq := Live.visit attend (show (Pay.Goal.orbit name.count.val).points Q s.δ r False q from a)
    exact Nat.le_trans (Nat.le_of_eq eq) (Nat.le_add_right _ _)
  | some j =>
    rw [x] at a
    let z := Q.chart.step r name.count.val
    have prior : z<q := a.2.before
    have age : Q.clock s.δ q≤Q.clock s.δ z+2000*s.δ := a.2.maxCost
    have front : S.first≤z := Nat.le_trans early (Q.chart.order_time (Nat.zero_le _) r)
    obtain ⟨_,_,b⟩ := attend
    have stage : block Q z=block Q r+name.count.val :=
      Q.proceed b rfl (Nat.lt_trans prior a.2.alive)
    change block Q q≤block Q r+_+_
    rw [←stage]
    apply Nat.le_of_not_gt
    intro bad
    have spent : Q.clock s.δ z+5*(401*s.δ)≤Q.clock s.δ q :=
      (Cold.Pending.clear S.past t).spend F ok front bad
    have := (F.measured _ ok).pos
    omega

theorem high_life (ok : Almanac.permitted L (S.script t))
    (early : S.first≤r) (attend : Attend (F.changed (S.script t)) r)
    (yes : name.goal.points (F.line (erase (S.script t))) s.δ r False q)
    (first : block (F.changed (S.script t)) r≤block (F.changed (S.script t)) i+1000) :
    block (F.changed (S.script t)) q≤block (F.changed (S.script t)) i+capacity p := by
  have := high_delay ok early attend yes
  have := p.L.age
  have := p.L.window
  have := p.L.veryLong
  have := name.count.isLt
  unfold capacity
  omega


end Dossier
end
end GSH.Mixed.Cold

