module

public import GSH.Mixed.TraceRank

@[expose] public section

/-!
An interval of m visits with one possibly shortened edge. The
hinge can be the last visit, which also covers an ordinary run.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall PacketSpec
open scoped Classical
noncomputable section
variable {α M V D : Type} {d g δ r i j k q m n N : Nat}
    {P Q : Line} {p : Param} {h : Recent p}
    {w v : Journal α M D d}



structure Hinge (P : Line) (m i j q : Nat) : Prop where
  start : Alive P i
  pivot : Alive P j
  finish : Alive P q
  lt : i<j
  enough : P.earlier i j≤m
  tail : P.chart.step j (m-P.earlier i j)=q

namespace Hinge
variable (c : Hinge P m i j q)
include c

theorem pos : 0<P.earlier i j := P.lt_earlier.mpr c.lt

theorem le : j≤q := c.tail ▸ P.chart.order_time (Nat.zero_le _) j

theorem cap : q≤P.chart.step i m := by
  have a := P.earlier_def i j
  have b := P.chart.order_start a (m-P.earlier i j)
  rw [c.tail,←P.chart.step_add,Nat.add_sub_of_le c.enough] at b
  exact b

theorem length : 0<m := Nat.lt_of_lt_of_le c.pos c.enough

theorem upper (a : P.Measured δ g) :
    P.clock δ q≤P.clock δ i+100*(m*δ) :=
  Nat.le_trans (P.ordered δ (Nat.le_min.mpr ⟨c.cap,Nat.le_of_lt c.finish.1⟩))
    (a.interval_high c.start.1)

theorem lower (a : P.Measured δ g) :
    P.clock δ i+5*((m-1)*δ)≤P.clock δ q := by
  have k : P.chart.step i (P.earlier i j-1)<j :=
    P.lt_earlier.mp (Nat.sub_lt c.pos (Nat.succ_pos _))
  have u := Nat.le_trans (a.interval_low c.start.2 (Nat.lt_trans k c.pivot.1))
    (P.ordered δ (Nat.le_of_lt k))
  have live : P.chart.step j (m-P.earlier i j)<P.bound := by rw [c.tail];exact c.finish.1
  have end₀ := a.interval_low c.pivot.2 live
  rw [c.tail] at end₀
  rw [show m-1=(P.earlier i j-1)+(m-P.earlier i j) from by
    have := c.pos;have := c.enough;omega,Nat.add_mul]
  omega

theorem width (a : P.Measured δ g) (room : 22≤m) :
    P.clock δ i+101*δ≤P.clock δ q := by
  have u : 21*δ≤(m-1)*δ := Nat.mul_le_mul_right _ (by omega)
  have := c.lower a
  omega

end Hinge

structure Storage (p : Param) (δ g : Nat) : Prop where
  long : 22≤p.hist
  plate : (100*(p.hist*δ))/g≤p.B

theorem Hinge.namedPast {a : Nat} (c : Hinge P p.hist i j q)
    (e : P.Measured δ g) (room : Storage p δ g)
    (low : i≤a) (high : a<q) (active : Alive P a) :
    ∃ z : Rank p, NamedPast P δ a q z := by
  have k := e.rank_index c.finish.2 c.finish.1
    (P.ordered δ (Nat.le_of_lt high))
    (Nat.le_trans (c.upper e) (Nat.add_le_add_right (P.ordered δ low) _))
  have z := P.rank_strict δ high active.2 (Nat.le_refl _)
  have h := room.plate
  exact ⟨⟨P.rank δ (P.clock δ a) q-1,by omega⟩,active,c.finish,high,
    by unfold Line.slot;dsimp;omega⟩

theorem Hinge.name (c : Hinge P p.hist i j q)
    (e : P.Measured δ g) (room : Storage p δ g) :
    ∃ h : Recent p, ∀ r, r<i → RankTrace P δ h r i j q := by
  have many := room.long
  obtain ⟨z,u⟩ := c.namedPast e room (Nat.le_refl _) (Nat.lt_of_lt_of_le c.lt c.le) c.start
  obtain ⟨y,a⟩ : ∃ y : Option (Rank p), match y with
      | none => j=q ∧ Alive P q
      | some b => NamedPast P δ j q b := by
    rcases Nat.eq_or_lt_of_le c.le with h|h
    · exact ⟨none,h,c.finish⟩
    obtain ⟨t,f⟩ := c.namedPast e room (Nat.le_of_lt c.lt) h c.pivot
    exact ⟨some t,f⟩
  let h : Recent p := fun k => if k.val=0 then some z else if k.val=1 then y else none
  refine ⟨h,fun r l => ⟨l,c.lt,c.le,⟨z,?_,u⟩,?_,?_⟩⟩
  · simp [earlierName,h,show 0<p.hist by omega]
  · have k : earlierName h 1=y := by simp [earlierName,h,show 1<p.hist by omega]
    rw [Restart,k];exact a
  have pos := c.pos
  have eq := c.enough
  refine ⟨⟨P.earlier i j-1,by omega⟩,by dsimp;omega,?_⟩
  dsimp only
  rw [Nat.sub_add_cancel pos]
  exact c.tail

theorem RankTrace.hinge (e : RankTrace P δ h r i j q) : Hinge P p.hist i j q := by
  obtain ⟨a,b,d⟩ := e.sites
  obtain ⟨_,lt,_,_,_,k,x,y⟩ := e
  exact ⟨a,b,d,lt,by rw [x];exact k.isLt,by rw [x];exact y⟩

end
end GSH.Mixed.Cold

