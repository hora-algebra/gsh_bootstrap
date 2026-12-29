module

public import GSH.Mixed.LineRank

@[expose] public section

/-!
Fresh openings use physical gaps, never the symbol indices.
The installed request is restricted to the current marker.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Pay (Goal Limits Offer)
variable {P Q : Line} {i j k a q r m δ : Nat} {t : Tape α M D d}

open GSH.Mixed.PacketSpec
variable {p : Param} {T : Action α M V}

open Journal Almanac
variable {R : Raw α g} {C : Code α M}
    {F : Almanac T R s C L D}
    {x y z u : Tape α M D g.d} {w : Journal α M D g.d}
    {o : Ticket p M V}

variable {v : Journal α M D g.d} {o' : Ticket p M V}


structure Source (F : Almanac T R s C L D) (p : Param) (m : Nat) where
  ask : Journal α M D g.d → Nat → Nat → Option (Ticket p M V)
  finite : Arc ask
  unique : ∀ ⦃w i a b o u⦄, ask w i a=some o → ask w i b=some u → a=b
  stable : ∀ ⦃r w v q i a o⦄, CommonSite F r w v q → r≤i →
    block (F.changed w) i+m≤block (F.changed w) q →
    i≤a → a<q → ask w i a=some o → ask v i a=some o

namespace Source
variable (N : Source F p m)

def draw (w : Journal α M D g.d) (old : Option (Ticket p M V))
    (x : Tape α M D g.d) : Nat → Nat → Option (Ticket p M V)
  | 0,a => if a=0 then old else none
  | i+1,a => if FirstGap x i ∧ FirstGap x a ∧ i≤a then
      N.ask (attach w x) (point w x i) (point w x a)
    else none

theorem marked (w : Journal α M D g.d) (old : Option (Ticket p M V)) :
    Span (fun t i j => N.draw w old t (i+1) j) := by
  apply ((FirstGap.regular.left.two FirstGap.regular.right And).cases
    (N.finite.onSuffix w) (Pos.fixed none).left).congr
  intro t i j l _
  simp only [draw,l,and_true]
  split <;> simp_all only

variable {old : Option (Ticket p M V)}

theorem first :
    N.draw w old x (i+1) a=some o ↔ FirstGap x i ∧ FirstGap x a ∧ i≤a ∧
      N.ask (attach w x) (point w x i) (point w x a)=some o := by
  rw [draw]
  split
  · next k => exact ⟨fun g => ⟨k.1,k.2.1,k.2.2,g⟩,fun v => v.2.2.2⟩
  next u =>
    exact ⟨fun p => by contradiction,fun v => (u ⟨v.1,v.2.1,v.2.2.1⟩).elim⟩

theorem initial :
    N.draw w old x 0 a=some o ↔ a=0 ∧ old=some o := by
  rw [draw];split <;> simp_all

def shots (w : Journal α M D g.d) (old : Option (Ticket p M V)) :
    Shots (Symbol α M D g.d) p M V where
  draw := N.draw w old
  fresh := N.marked w old
  installed := by
    apply (Pos.first_zero.map (fun g => if g then none else old)).congr
    intro x i _
    simp only [draw]
    by_cases e : i=0
    · subst i;simp
    rw [ite_eq_right e,ite_eq_left (Nat.pos_of_ne_zero e)]
  order := by
    intro x i a o v
    cases i with
    | zero => exact Nat.zero_le _
    | succ i => exact (N.first.mp v).2.2.1

  unique := by
    intro x i a b o u h k
    cases i with
    | zero => exact (N.initial.mp h).1.trans (N.initial.mp k).1.symm
    | succ i =>
      obtain ⟨_,e,_,v⟩ := N.first.mp h
      obtain ⟨_,d,_,s⟩ := N.first.mp k
      rw [←local_point w e,←local_point w d,N.unique v s]

theorem causal (w : Journal α M D g.d) (old : Option (Ticket p M V)) :
    (N.shots w old).Causal F w m := by
  intro x y z i a o h _ due open₀ normal
  change N.draw w old (x++y) i a=some o at open₀
  change N.draw w old (x++z) i a=some o
  cases i with
  | zero => exact open₀
  | succ i =>
    obtain ⟨e,d,l,g⟩ := N.first.mp open₀
    have lo := normal.2.2.1
    have lim : a≤x.length := by
      apply Classical.byContradiction;intro n
      exact (Nat.not_le_of_gt lo) (point_order w (x++y) (by omega))
    have ii := Nat.le_trans l lim
    rw [cut] at lo
    have high := due.resolve_left (Nat.succ_ne_zero i)
    rw [Nat.add_sub_cancel,cut] at high
    have r := N.stable h (bounds w _ _).1 high (point_order w _ l) lo g
    rw [point_common w ii y z,point_common w lim y z] at r
    exact N.first.mpr ⟨(FirstGap.crossing ii y z).mp e,(FirstGap.crossing lim y z).mp d,l,r⟩

end Source
end
end GSH.Mixed.Cold
