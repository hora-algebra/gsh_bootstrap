module

public import GSH.Mixed.Travel

@[expose] public section

/-!
Possible openings and their unique counting anchors. A draw
can have arbitrarily many candidate positions to inspect but
one immutable returned ticket. Index zero is reserved for
the installation, with no search before the present episode.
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


structure Shots (A : Type) (p : Param) (M V : Type) where
  draw : List A → Nat → Nat → Option (Ticket p M V)
  fresh : Span (fun t i a => draw t (i+1) a)
  installed : Pos (fun t a => draw t 0 a)
  order : ∀ {t i a o}, draw t i a=some o → i-1≤a
  unique : ∀ {t i a b o u}, draw t i a=some o → draw t i b=some u → a=b

namespace Shots
variable (S : Shots (Symbol α M D g.d) p M V)
variable (F) (w : Journal α M D g.d)

def Submitted (x : Tape α M D g.d) (i j : Nat) (b : Bid p M V) :=
  ∃ a o, S.draw x i a=some o ∧ F.Travel w x a j o ∧ payoff (T:=T) x a j o=b

def submitted (x : Tape α M D g.d) (i j : Nat) : Option (Bid p M V) :=
  if h : ∃ b, S.Submitted F w x i j b then some h.choose else none

variable {S F w} {d₀ d₁ : Bid p M V}

namespace Submitted

theorem eq (h : S.Submitted F w x i j d₀) (r : S.Submitted F w x i k d₁) :
    j=k ∧ d₀=d₁ := by
  obtain ⟨a,o,h,m,rfl⟩ := h
  obtain ⟨b,u,r,n,rfl⟩ := r
  have e := S.unique h r
  subst b
  rw [h] at r
  obtain rfl := Option.some.inj r
  obtain rfl := m.unique n
  exact ⟨rfl,rfl⟩

theorem bounds (h : S.Submitted F w x i j d₀) : i-1≤j ∧ j≤x.length := by
  obtain ⟨k,_,v,b,_⟩ := h
  exact ⟨Nat.le_trans (S.order v) b.within.1,b.within.2⟩

theorem perm (h : S.Submitted F w x i j d₀) : permitted L (attach w x) := by
  obtain ⟨_,_,_,v,_⟩ := h
  exact v.1

theorem valid (h : S.Submitted F w x i j d₀) : d₀.plan.valid := by
  obtain ⟨_,_,_,v,rfl⟩ := h
  exact v.2.1

end Submitted

theorem exact : S.submitted F w x i j=some d₀ ↔ S.Submitted F w x i j d₀ := by
  unfold submitted
  split
  · next h =>
    exact ⟨fun e => Option.some.inj e ▸ h.choose_spec,
      fun p => congrArg some (Submitted.eq h.choose_spec p).2⟩
  · next h => exact ⟨fun e => by contradiction,fun p => (h ⟨_,p⟩).elim⟩

theorem graph :
    S.submitted F w x i j=some d₀ ↔
      ∃ a, i-1≤a ∧ a≤j ∧ F.deliver w (S.draw x i a) x a j=some d₀ := by
  rw [exact]
  constructor
  · rintro ⟨a,o,e,h,rfl⟩
    exact ⟨_,S.order e,h.within.1,by rw [e,deliver];simp only [Option.bind_some,h,ite_true]⟩
  rintro ⟨a,_,_,p⟩
  unfold deliver at p
  cases l : S.draw x i a with
  | none => rw [l] at p;contradiction
  | some o =>
    rw [l] at p
    simp only [Option.bind_some] at p
    split at p
    · exact ⟨_,_,l,by assumption,Option.some.inj p⟩
    contradiction

variable (S F w)

theorem fresh_test :
    Span (fun x i j => S.submitted F w x (i+1) j) := by
  apply S.fresh.forward (F.delivers w)
  intro t i j a _ _
  simpa only [Nat.add_sub_cancel] using
    (graph (S:=S) (F:=F) (w:=w) (x:=t) (i:=i+1) (j:=j) (d₀:=a))

theorem old_test : Pos (fun x j => S.submitted F w x 0 j) := by
  let h := Pos.first_zero.left.two S.installed.right
    (fun c v => if c then none else v)
  have v : Span (fun x i j =>
      if i=0 then S.submitted F w x 0 j else none) := by
    apply h.forward (F.delivers w)
    intro x i j b _ _
    by_cases l : 0<i
    · simp only [l,Nat.ne_of_gt l,ite_false,ite_true,deliver,Option.bind_none,
        reduceCtorEq,and_false,exists_false]
    have r := Nat.eq_zero_of_le_zero (Nat.le_of_not_gt l)
    subst i
    simp only [ite_true,Nat.lt_irrefl,ite_false]
    exact graph
  simpa only [ite_true] using v.initial

end Shots
end
end GSH.Mixed.Cold
