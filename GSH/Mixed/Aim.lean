module

public import GSH.Mixed.Issuance
public import GSH.Mixed.PacketPrefix

@[expose] public section

/-!
An ordinary appointment can be read from its first counting
site. For a recalled low plan the optional cap is its remaining
allowance from the most recent age reference, not a new count.
A missing compulsory post can be used only by the terminal
test and leaves no completed visit.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Pay (Goal Limits Offer)
variable {P Q : Line} {i j k a q r m δ : Nat} {t : Tape α M D d}


structure Aim where
  target : Goal
  cap : Option Nat

namespace Aim
variable (A : Aim)

def general : Bool := match A.target with
  | .general .. => true
  | _ => false

def Ends := A.target=.terminal

def left (P : Line) (a q : Nat) := ∀ n, A.cap=some n → P.Fewer a n q

def Moves (P : Line) (δ a q : Nat) :=
  a<q ∧ Alive P a ∧ A.target.points P δ a False q ∧ A.left P a q

def Closes (P : Line) (a : Nat) :=
  A.Ends ∧ (Alive P a → A.left P a P.bound)

variable {A}

theorem Moves.unique (m : A.Moves P δ a i) (n : A.Moves P δ a j) : i=j :=
  Goal.unique m.2.2.1 n.2.2.1

theorem Moves.open (m : A.Moves P δ a i) : ¬A.Ends := by
  intro bad
  have e := m.2.2.1
  rw [bad] at e
  exact e.2

theorem Moves.site (m : A.Moves P δ a i) : Alive P i := by
  have e := m.2.2.1
  cases z : A.target with
  | orbit n =>
    rw [z] at e
    exact Orbit.alive (i:=a) ⟨e.1,n,e.2.2⟩ e.2.1
  | general n k =>
    rw [z] at e
    exact ⟨e.2.alive,e.2.isSite⟩
  | terminal => exact (m.open z).elim

theorem Moves.ordinary (m : A.Moves P δ a i) (start : Attend P a)
    (g : A.general=false) : Attend P i := by
  have e := m.2.2.1
  cases z : A.target with
  | orbit n =>
    rw [z] at e
    exact start.add ⟨e.1,n,e.2.2⟩
  | general n k => simp [general,z] at g
  | terminal => exact (m.open z).elim

theorem Moves.transfer (m : A.Moves P δ a i)
    (shown : P.Exposed Q q) (site : P.site q) (e : i≤q) : A.Moves Q δ a i := by
  have low := Nat.le_trans (Nat.le_of_lt m.1) e
  refine ⟨m.1,⟨Nat.lt_of_le_of_lt low shown.other,
    (shown.same _ low).symm.trans m.2.1.2⟩,
    (Goal.exposed shown site e low).mp m.2.2.1,?_⟩
  exact fun n k => (shown.cap e).mp (m.2.2.2 n k)

theorem left_some (h : A.cap=some m) : A.left P a j ↔ P.Fewer a m j := by
  constructor
  · exact fun a => a _ h
  intro v n e
  rw [h] at e
  exact Option.some.inj e ▸ v

theorem left_none (h : A.cap=none) : A.left P i j := by
  intro n e;rw [h] at e;contradiction

end Aim

namespace Progression
variable {good : Tape α M D d → Prop} {P : Tape α M D d → Line}
variable (H : Progression good P δ)
include H

theorem appointments (g : Goal) :
    Arc (fun t i j => good t ∧ Alive (P t) i ∧ g.points (P t) δ i False j) := by
  cases g with
  | orbit n =>
    apply (H.visit n).iff
    intro t i j _ _
    exact ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,b.2,d⟩,fun ⟨a,b,c,_,d⟩ => ⟨a,b,c,d⟩⟩
  | general n k =>
    apply (H.named ⟨n,k⟩).iff
    intro t i j _ _
    exact ⟨fun ⟨a,b,c⟩ => ⟨a,b,b.2,c⟩,fun ⟨a,b,_,c⟩ => ⟨a,b,c⟩⟩
  | terminal =>
    apply ((Arc.literal H.regular).map (fun _ => False)).iff
    · intro t i j _ _
      exact ⟨False.elim,fun h => h.2.2.2⟩


theorem not_fewer (n : Nat) :
    Arc (fun t i j => good t ∧ Alive (P t) i ∧ ¬(P t).Fewer i n j) := by
  apply ((H.visit n).between Arc.positive).iff
  intro t i j _ _
  constructor
  · rintro ⟨k,_,_,⟨a,b,c,rfl⟩,d⟩
    exact ⟨a,b,fun e => e ⟨_,Nat.le_refl _,d,c⟩⟩
  rintro ⟨a,b,c⟩
  have d := Classical.byContradiction c
  obtain ⟨k,l,r,s⟩ := d
  have m := (P t).chart.order_time l i
  have y : i≤(P t).chart.step i n := (P t).chart.order_time (Nat.zero_le _) i
  exact ⟨_,y,Nat.le_of_lt (Nat.lt_of_le_of_lt m r),
    ⟨a,b,Nat.lt_of_le_of_lt m s,rfl⟩,Nat.lt_of_le_of_lt m r⟩

theorem go (A : Aim) :
    Arc (fun t i j => good t ∧ A.Moves (P t) δ i j) := by
  have k := (H.appointments A.target).two Arc.positive And
  cases e : A.cap with
  | none =>
    apply k.iff
    intro t i j _ _
    exact ⟨fun ⟨⟨a,b,c⟩,d⟩ => ⟨a,d,b,c,Aim.left_none e⟩,
      fun ⟨a,d,b,c,_⟩ => ⟨⟨a,b,c⟩,d⟩⟩
  | some n =>
    apply (k.two (H.not_fewer n) (fun a b => a ∧ ¬b)).iff
    intro t i j _ _
    constructor
    · rintro ⟨⟨⟨a,b,c⟩,d⟩,m⟩
      exact ⟨a,d,b,c,(Aim.left_some e).mpr (Classical.byContradiction (fun x => m ⟨a,b,x⟩))⟩
    rintro ⟨a,d,b,c,g⟩
    exact ⟨⟨⟨a,b,c⟩,d⟩,fun ⟨_,_,u⟩ => u ((Aim.left_some e).mp g)⟩

theorem stop (A : Aim) (room : ∀ t, good t → (P t).bound≤headAt t+1) :
    Marked (fun t a => good t ∧ A.Closes (P t) a) := by
  cases e : A.cap with
  | none =>
    apply ((Marked.word H.regular).map (fun a => a ∧ A.Ends)).iff
    intro t i _
    exact ⟨fun ⟨a,b⟩ => ⟨a,b,fun _ => Aim.left_none e⟩,fun ⟨a,b,_⟩ => ⟨a,b⟩⟩
  | some n =>
    apply ((Marked.word H.regular).two (H.visit n).after
      (fun a b => a ∧ A.Ends ∧ ¬b)).iff
    intro t i _
    constructor
    · rintro ⟨a,b,c⟩
      refine ⟨a,b,fun k => (Aim.left_some e).mpr ?_⟩
      rw [(P t).fewer_iff (Nat.le_refl _)]
      have l : i≤(P t).chart.step i n := (P t).chart.order_time (Nat.zero_le _) i
      have := room t a
      exact Nat.le_of_not_gt fun m => c ⟨_,l,by omega,a,k,m,rfl⟩
    rintro ⟨a,b,c⟩
    exact ⟨a,b,fun ⟨_,_,_,_,k,h,u⟩ => (Aim.left_some e).mp (c k)
      ⟨n,Nat.le_refl _,by rw [u];exact h,by rw [u];exact h⟩⟩

end Progression
end
end GSH.Mixed.Cold
