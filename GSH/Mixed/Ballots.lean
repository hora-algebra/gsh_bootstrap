module

public import GSH.Mixed.Author

@[expose] public section

/-!
Read the unique target and its numerical action, allowing
missing and invalid awards. These observations have no hidden
dependence on an absolute position in the tape.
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

variable {S : Shots (Symbol α M D g.d) p M V}
    {d₀ d₁ : Bid p M V}

variable {K Y : Type}
namespace Shots
variable (S F w)
variable (A : Author (Symbol α M D g.d) p M V K Y) (m : Nat)


theorem fresh_graph : Span (fun x i j => (S.request F w A m x (i+1)).pos=j) := by
  have late := Pos.first_zero.right.two (S.fresh_test F w) (fun b v => b ∧ v≠none)
  have yes := (S.fresh_test F w).map (fun v => ∃ a, v=some a)
  apply ((Pos.first_zero.right.two yes Prod.mk).two late.after.left
    (fun k l => if k.1 then k.2 else ¬l)).iff
  intro t i j _ _
  by_cases e : 0<j
  · rw [ite_eq_left e]
    exact (destination (Nat.ne_of_gt e)).symm
  have k := Nat.eq_zero_of_le_zero (Nat.le_of_not_gt e)
  subst j
  rw [ite_eq_right e,no_later,Nat.add_sub_cancel]

theorem installed_graph : Pos (fun x j => (S.request F w A m x 0).pos=j) := by
  have late := Pos.first_zero.right.two (S.old_test F w).right (fun b v => b ∧ v≠none)
  have yes := (S.old_test F w).map (fun v => ∃ a, v=some a)
  have z := (late.after.left.initial)
  apply ((Pos.first_zero.two yes Prod.mk).two z
    (fun k l => if k.1 then k.2 else ¬l)).iff
  intro t j _
  by_cases e : 0<j
  · rw [ite_eq_left e]
    exact (destination (Nat.ne_of_gt e)).symm
  have k := Nat.eq_zero_of_le_zero (Nat.le_of_not_gt e)
  subst j
  rw [ite_eq_right e,no_later]

def castAt (x : Tape α M D g.d) (i j : Nat) :=
  (S.submitted F w x i j).map (fun d => readReq (report F w A m x i j d))

def chooseAt (x : Tape α M D g.d) (i : Nat) :=
  if (∃ r : Nat × Bid p M V, S.Submitted F w x i r.1 r.2) then
    some (readReq (S.request F w A m x i)) else none

theorem unique_submission (x : Tape α M D g.d) (i : Nat) (b : Decision K Y V) :
    S.chooseAt F w A m x i=some b ↔
      ∃ j, i-1≤j ∧ j≤x.length ∧ S.castAt F w A m x i j=some b := by
  constructor
  · unfold chooseAt
    split
    · next yes =>
      intro h
      obtain ⟨⟨j,d⟩,k⟩ := yes
      obtain ⟨l,r⟩ := Submitted.bounds k
      refine ⟨j,l,r,?_⟩
      rw [castAt,exact.mpr k,Option.map_some]
      rw [k.writes] at h
      exact h
    intro h;contradiction
  rintro ⟨j,_,_,k⟩
  obtain ⟨d,v,t⟩ := Option.map_eq_some_iff.mp k
  have a := exact.mp v
  have yes : ∃ r : Nat × Bid p M V, S.Submitted F w x i r.1 r.2 := ⟨(j,d),a⟩
  rw [chooseAt,ite_eq_left yes,a.writes]
  exact congrArg some t

theorem selected (x : Tape α M D g.d) (i : Nat) :
    (S.chooseAt F w A m x i).getD (readReq A.blank)=readReq (S.request F w A m x i) := by
  unfold chooseAt
  split
  · rfl
  next e => rw [request,dite_eq_right e];rfl

theorem answers :
    Span (fun x i j => S.castAt F w A m x (i+1) j) := by
  let g := fun (o : Option (Bid p M V)) (x : Tape α M D g.d) (i j : Nat) =>
    o.map (fun d => Decision.mk (d.plan.mode=Pay.Mode.terminalV ∨
      (permitted L (attach w x) ∧
       block (F.changed (attach w x)) (point w x i)+m ≤
        block (F.changed (attach w x)) (point w x j)))
      d.plan.aim.general (decide (d.plan.mode=Pay.Mode.terminalV)) (A.decide x j d) d.amount)
  have q (o : Option (Bid p M V)) : Span (g o) := by
    cases o with
    | none => exact (Pos.fixed none).left
    | some d =>
      exact ((F.recorded.blocks m).onSuffix w).two (A.finite d).right (fun v r =>
        some (Decision.mk (d.plan.mode=Pay.Mode.terminalV ∨ v)
          d.plan.aim.general (decide (d.plan.mode=Pay.Mode.terminalV)) r d.amount))
  apply ((S.fresh_test F w).bind q).congr
  intro x i j _ _
  unfold castAt
  cases h : S.submitted F w x (i+1) j with
  | none => rfl
  | some d =>
    have ok := (exact.mp h).perm
    simp only [g,Option.map_some,readReq,report,ready,ok,true_and,
      Nat.add_sub_cancel,Nat.succ_ne_zero,false_or]

theorem initial :
    Pos (fun x j => S.castAt F w A m x 0 j) := by
  let g := fun (o : Option (Bid p M V)) (x : Tape α M D g.d) (j : Nat) =>
    o.map (fun d => Decision.mk True d.plan.aim.general
      (decide (d.plan.mode=Pay.Mode.terminalV)) (A.decide x j d) d.amount)
  have q (o : Option (Bid p M V)) : Pos (g o) := by
    cases o with
    | none => exact Pos.fixed none
    | some d =>
      exact (A.finite d).map (fun r => some (Decision.mk True
        d.plan.aim.general (decide (d.plan.mode=Pay.Mode.terminalV)) r d.amount))
  apply ((S.old_test F w).bind q).congr
  intro x j _
  simp only [g,castAt,readReq,report,ready,true_or,or_true]

theorem issue : Issuance (S.request F w A m) := by
  refine ⟨S.inside F w A m,S.fresh_graph F w A m,S.installed_graph F w A m,?_,?_⟩
  · have q : Pos (fun x i => S.chooseAt F w A m x (i+1)) := by
      apply (S.answers F w A m).pull
      intro t i b _
      simpa only [Nat.add_sub_cancel] using S.unique_submission F w A m t (i+1) b
    apply (q.map (fun a => a.getD (readReq A.blank))).congr
    exact fun _ _ _ => S.selected _ _ _ _ _ _
  have c : Pos (fun x _ => S.chooseAt F w A m x 0) := by
    have g : Pos (fun x i => if i=0 then S.chooseAt F w A m x 0 else none) := by
      have k := Pos.first_zero.left.two (S.initial F w A m).right
        (fun b r => if b then none else r)
      apply k.pull
      intro x i a _
      by_cases e : i=0
      · subst i;simp only [ite_true,Nat.lt_irrefl,ite_false]
        exact S.unique_submission F w A m x 0 a
      have l : 0<i := by omega
      simp only [e,l,ite_true,ite_false,reduceCtorEq,and_false,exists_false]
    simpa only [ite_true] using g.left.initial
  have b := c.raw.start []
  exact (b.map (fun a => a.getD (readReq A.blank))).by_equal
    (fun t x k => (S.selected F w A m t 0).symm.trans (k.trans (S.selected F w A m x 0)))

end Shots
end
end GSH.Mixed.Cold
