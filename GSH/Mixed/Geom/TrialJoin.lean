module

public import GSH.Mixed.Geom.TrialSupply

@[expose] public section

/-! Concatenating arbitrary legal words at one trial contact.
The earlier interpretation is evaluated with its original
incoming context. The right interpretation is evaluated with
its own reference context on exactly the same future suffix. -/
set_option autoImplicit false
namespace GSH.Mixed.Trial
open GSH.Avoider GSH.Pay
open scoped Classical
noncomputable section

variable {α V I : Type} {g : RawScale} {R : Raw α g}
    {w u z t : Word α} {p q h v : Nat} {a : Region}
    {i : V ⊕ I} {l r : I}

open Geom

theorem take_part (w : Word α) (lo : p≤q) :
    w.take p++part w p q=w.take q := by
  unfold part
  rw [←List.take_add,Nat.add_sub_of_le lo]

theorem fragment_of_take (R : Raw α g) (live : q≤w.length)
    (eq : u.take q=w.take q) : Fragment R w u 0 q := by
  have len := congrArg List.length eq
  rw [List.length_take,List.length_take,Nat.min_eq_left live] at len
  have b := Fragment.take R (w:=u) (show q≤u.length by omega)
  rw [eq] at b
  exact (Fragment.take R live).then_same b.symm

namespace Cut
variable (l : Cut α)

def join (z w : Word α) := l.word.take l.a++(z++w)

def resume (z : Word α) := l.a+z.length

theorem left (z w : Word α) : (l.join z w).take l.a=l.word.take l.a := by
  have early := Nat.le_trans l.order (Nat.le_of_lt l.before)
  have eq : (l.word.take l.a).length=l.a := by rw [List.length_take,Nat.min_eq_left early]
  exact (congrArg (fun n => (l.join z w).take n) eq).symm.trans List.take_left

theorem western (R : Raw α g) (z w : Word α) :
    Fragment R l.word (l.join z w) 0 l.a :=
  fragment_of_take R (Nat.le_trans l.order (Nat.le_of_lt l.before)) (l.left z w)

theorem from_left (z w : Word α) (early : p≤l.a) :
    (l.join z w).drop p=part l.word p l.a++(z++w) := by
  have bound := Nat.le_trans l.order (Nat.le_of_lt l.before)
  have eq : (l.word.take p).length=p := by rw [List.length_take,Nat.min_eq_left (by omega)]
  rw [join,←take_part l.word early,List.append_assoc]
  exact (congrArg (fun n => (l.word.take p++(part l.word p l.a++(z++w))).drop n) eq).symm.trans
    List.drop_left

theorem stop (z w : Word α) : (l.join z w).drop l.a=z++w := by
  rw [l.from_left z w (Nat.le_refl _)]
  simp [part]

theorem after (z w : Word α) : (l.join z w).drop (l.resume z)=w := by
  rw [resume,←List.drop_drop,l.stop,List.drop_left]

theorem pad (z w : Word α) : part (l.join z w) l.a (l.resume z)=z := by
  rw [part,l.stop,resume,Nat.add_sub_cancel_left,List.take_left]

theorem full (z w : Word α) : (l.join z w).length=l.resume z+w.length := by
  have early := Nat.le_trans l.order (Nat.le_of_lt l.before)
  rw [join,List.length_append,List.length_take,Nat.min_eq_left early,List.length_append,
    ←Nat.add_assoc]
  rfl

theorem given (z w : Word α) (r : Cut α) (cov : OffsetCovariant R) :
    Slide R (l.join z w) (r.apply w) (l.resume z) r.b := by
  refine ⟨cov,by rw [l.full];omega,?_,by rw [l.after,r.anchor]⟩
  rw [Cut.apply,List.length_append,List.length_take,Nat.min_eq_left (Nat.le_of_lt r.before)]
  omega

theorem extend {l : Cut α} (e : l.right false u) (extra : Word α) :
    ∃ j, l.front≤j ∧ j<l.word.length ∧
      l.apply (u++extra)=l.word.take j++extra := by
  obtain ⟨j,lo,front,hi,rfl⟩ := e
  exact ⟨j,front,hi,by rw [apply,←List.append_assoc,take_part _ (Nat.le_of_lt lo)]⟩

end Cut
end
end GSH.Mixed.Trial
