module

public import GSH.Mixed.Ticket
public import GSH.Mixed.Bridge

@[expose] public section

/-!
A request contributes one bounded numerical value when its
name points to a marked target. A terminal uses the whole tape,
including the closing symbol and every coinciding zero operation.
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


structure Bid (p : Param) (M V : Type) where
  plan : Mandate p M V
  amount : V

abbrev Ordered (T : Action α M V) (x : Tape α M D d) (i j : Nat) :=
  prod T ((x.take j).drop i)

theorem Span.ordered (T : Action α M V) (hm : Listed M) :
    Span (Ordered (D:=D) (d:=d) T) := by
  apply (Tri.central (Observable.prod T hm)).congr
  intro x y z
  simp [Ordered,-List.append_assoc]

namespace Almanac
variable (F) (w : Journal α M D g.d)

def Normal (x : Tape α M D g.d) (a j : Nat) (o : Ticket p M V) :=
  FirstGap x j ∧ Attend (F.changed (attach w x)) (point w x a) ∧
    o.plan.aim.Moves (F.changed (attach w x)) s.δ (point w x a) (point w x j)

def Ending (x : Tape α M D g.d) (a j : Nat) (o : Ticket p M V) :=
  j=x.length ∧ Through x ∧ o.plan.aim.Closes (F.changed (attach w x)) (point w x a)

def Travel (x : Tape α M D g.d) (a j : Nat) (o : Ticket p M V) :=
  permitted L (attach w x) ∧ o.plan.valid ∧ FirstGap x a ∧
    (F.Normal w x a j o ∨ F.Ending w x a j o)

def payoff (x : Tape α M D g.d) (a j : Nat) (o : Ticket p M V) : Bid p M V :=
  ⟨o.plan,o.price (Ordered T x a j)⟩

def deliver (v : Option (Ticket p M V)) (x : Tape α M D g.d) (a j : Nat) :=
  v.bind (fun o => if F.Travel w x a j o then some (payoff (T:=T) x a j o) else none)

theorem travels (o : Ticket p M V) :
    Span (fun x a j => F.Travel w x a j o) := by
  have room (w : Journal α M D g.d) (ok : permitted L w) :
      (F.changed w).bound≤headAt w+1 := by
    simpa only [changed,route,Journal.erase_head] using! F.within _ ok
  have n := ((F.recorded.go o.plan.aim).onSuffix w).two
    ((F.recorded.attended.onSuffix w).left.two FirstGap.regular.right And) And
  have e := ((F.recorded.stop o.plan.aim room).onSuffix w).left.two
    ((Pos.tail_empty.two (Pos.word through_test) And).right) And
  apply (((n.two e Or).two FirstGap.regular.left And).map
    (fun a => o.plan.valid ∧ a)).iff
  intro x a j _ _
  constructor
  · rintro ⟨v,⟨⟨h,m⟩,⟨_,k⟩,l⟩|⟨⟨h,c⟩,b,y⟩,u⟩
    · exact ⟨h,v,u,.inl ⟨l,k,m⟩⟩
    exact ⟨h,v,u,.inr ⟨b,y,c⟩⟩
  rintro ⟨h,v,u,⟨l,k,m⟩|⟨b,y,c⟩⟩
  · exact ⟨v,.inl ⟨⟨h,m⟩,⟨h,k⟩,l⟩,u⟩
  exact ⟨v,.inr ⟨⟨h,c⟩,b,y⟩,u⟩

theorem delivers (v : Option (Ticket p M V)) : Span (F.deliver w v) := by
  cases v with
  | none => exact (Pos.fixed none).left
  | some o =>
    exact (F.travels w o).two (Span.ordered (D:=D) (d:=g.d) T F.hm)
      (fun k g => if k then some (Bid.mk o.plan (o.price g)) else none)

end Almanac

namespace Almanac.Travel
variable (h : F.Travel w x a j o)
include h

theorem unique (h' : F.Travel w x a i o) : j=i := by
  rcases h.2.2.2 with m|n <;> rcases h'.2.2.2 with k|l
  · have e := m.2.2.unique k.2.2
    rw [←local_point w m.1,←local_point w k.1,e]
  · exact (m.2.2.open l.2.2.1).elim
  · exact (k.2.2.open n.2.2.1).elim
  exact n.1.trans l.1.symm

theorem within : a≤j ∧ j≤x.length := by
  rcases h.2.2.2 with m|n
  · exact ⟨Nat.le_of_not_gt (fun bad =>
      Nat.not_le_of_lt m.2.2.1 (point_order w x (Nat.le_of_lt bad))),m.1.1⟩
  rw [n.1]
  exact ⟨h.2.2.1.1,Nat.le_refl _⟩

theorem ord (u : o.plan.mode≠Pay.Mode.terminalV) :
    F.Normal w x a j o :=
  h.2.2.2.resolve_right fun e => u ((Mandate.terminal h.2.1).mpr e.2.2.1)

theorem term (u : o.plan.mode=Pay.Mode.terminalV) :
    F.Ending w x a j o :=
  h.2.2.2.resolve_left fun e => e.2.2.open ((Mandate.terminal h.2.1).mp u)

end Almanac.Travel
end
end GSH.Mixed.Cold
