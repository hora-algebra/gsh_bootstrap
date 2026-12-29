module

public import GSH.FineSignal.Checked

@[expose] public section

/-!
Selection from the product of groups and copies. The wide
constraints come from the canonical lists, each independent of
the label to be chosen. The proof works before supplying any
representative of the coarse or fine tags.
-/
set_option autoImplicit false
namespace GSH.FineSignal
open Mix Count
abbrev Groups (J : Nat) := Fin (2*J+3)
abbrev Copies (J K : Nat) := Fin (10*J+K+10)
abbrev Label (D : Type) (J K : Nat) := D × Groups J × Copies J K
variable {D L H : Type} {J K : Nat} {m : Nat} {r : Int}

def owner (a : Label D J K) : Groups J := a.2.1
theorem readyLabels (d : Listed D) : Listed (Label D J K) :=
  d.prod ((Listed.fin _).prod (Listed.fin _))

namespace Scale
variable (S : Scale L H m r) {I : Type}

def blocked (π : I → S.View × S.View) (p : I → Prop) (a : L) :=
  ∃ i, p i ∧ S.forbid (π i).1 (π i).2 a

def preempt (z : Int) (g : H) :=
  ∃ a, S.A.preliminary (S.decode z)=some (a,a) ∧ S.A.owner a=g

theorem one (z : Int) : Small (S.preempt z) 1 := by
  apply Small.unique
  rintro g h ⟨a,eq,rfl⟩ ⟨b,eq',rfl⟩
  exact congrArg _ (Prod.mk.inj (Option.some.inj (eq.symm.trans eq'))).1

theorem room (z : Int) (π : I → S.View × S.View)
    {p : I → Prop} (h : Small p J) {g : H}
    (first : ¬S.preempt z g) (avoid : ∀ i, p i →
      ¬(S.special (π i).1 g ∨ S.special (π i).2 g))
    {f : Copies J K → L} (inj : ∀ x y, f x=f y → x=y)
    (own : ∀ x, S.A.owner (f x)=g)
    {q : L → Prop} (small : Small q K) :
    ∃ x, S.admissible z (f x) ∧ ¬S.blocked π p (f x) ∧ ¬q (f x) := by
  have field := h.bind (r:=fun i => S.test (π i).1 (π i).2 g) (fun i _ => S.four ..)
  have limits := field.or small
  have inv := limits.inverse (r:=fun x => (∃ i, p i ∧ S.test (π i).1 (π i).2 g (f x)) ∨ q (f x))
    f (fun x hx => hx) (fun x y _ _ e => inj x y e)
  obtain ⟨x,_,ok⟩ := inv.avoid (fin_nd _) (by rw [List.length_finRange];omega)
  refine ⟨x,fun a e bad => first ⟨a,e,bad.trans (own x)⟩,?_,fun h => ok (.inr h)⟩
  rintro ⟨i,ip,d⟩
  unfold forbid at d
  rw [own] at d
  exact d.elim (fun h => avoid i ip (.inl h)) (fun h =>
    h.elim (fun h => avoid i ip (.inr h)) (fun h => ok (.inl ⟨i,ip,h⟩)))

theorem available {S : Scale (Label D J K) (Groups J) m r}
    (own : ∀ x, S.A.owner x=owner x) (z : Int) (π : I → S.View × S.View)
    {p : I → Prop} (h : Small p J) {q : Label D J K → Prop} (small : Small q K)
    (d : D) :
    ∃ a, a.1=d ∧ S.admissible z a ∧ ¬S.blocked π p a ∧ ¬q a := by
  let bad := fun i g => S.special (π i).1 g ∨ S.special (π i).2 g
  have lose := h.bind (r:=bad) (fun _ _ => (S.atMost _).or (S.atMost _))
  obtain ⟨g,_,ok⟩ := (lose.or (S.one z)).avoid (fin_nd _) (by rw [List.length_finRange];omega)
  have live : ∀ i, p i → ¬bad i g := fun i e h => ok (.inl ⟨i,e,h⟩)
  obtain ⟨i,f⟩ := S.room z π h (fun e => ok (.inr e)) live
    (f:=fun x => (d,g,x)) (fun x y h => (Prod.mk.inj (Prod.mk.inj h).2).2)
    (fun _ => own _) small
  exact ⟨(d,g,i),rfl,f⟩

end Scale
end GSH.FineSignal
