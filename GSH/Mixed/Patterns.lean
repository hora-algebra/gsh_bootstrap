module

public import GSH.Mixed.Particles

@[expose] public section

/-!
Auxiliary language tests for completed geometric intervals.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open scoped Classical
noncomputable section
variable {A : Type}

def Joining (p q : List A → Prop) (x : List A) :=
  ∃ l r, x=l++r ∧ p l ∧ q r

namespace Observable
variable {p q : List A → Prop}

theorem iff (h : Observable p) (a : ∀ x, p x ↔ q x) : Observable q :=
  (funext fun x => propext (a x)) ▸ h

theorem plus (h : Observable p) (k : Observable q) :
    Observable (Joining p q) :=
  ((Bilateral.left h).two (Bilateral.right k) And).gap

theorem exists_of {I : Type} (i : Listed I) {f : List A → I → Prop}
    (h : ∀ j, Observable (fun x => f x j)) : Observable (fun x => ∃ j, f x j) :=
  (families i h).map (fun a => ∃ j, a j)

theorem empty_word : Observable (fun x : List A => x=[]) := by
  let C : Capsule A := ⟨Prop,PacketSpec.props,True,fun _ _ => False⟩
  refine ⟨C,?_⟩
  intro x y h
  cases x <;> cases y <;> simp_all [Capsule.read,C,Capsule.act]

theorem headed (e : A → Prop) (h : Observable p) :
    Observable (fun x => ∃ a y, x=a::y ∧ e a ∧ p y) := by
  obtain ⟨C,h⟩ := h
  let D : Capsule A := ⟨C.State × Prop,C.small.prod PacketSpec.props,
    (C.nil,False), fun a b => (C.add a b.1,e a ∧ C.met p b.1)⟩
  have test (x : List A) : C.met p (C.read x) ↔ p x := by
    constructor
    · rintro ⟨y,b,k⟩; exact h b ▸ k
    · intro k; exact ⟨x,rfl,k⟩

  have seen (x : List A) :
      D.read x=(C.read x,∃ a y, x=a::y ∧ e a ∧ p y) := by
    induction x with
    | nil => simp only [Capsule.read_nil,D]; simp
    | cons a x ih =>
      rw [Capsule.read_cons,ih]
      simp [D,test,and_assoc]
  refine ⟨D,?_⟩
  intro x y eq
  rw [seen,seen] at eq
  exact congrArg Prod.snd eq

theorem exact_word (x : List A) : Observable (fun y => y=x) := by
  induction x with
  | nil => exact empty_word
  | cons a x ih => exact (headed (fun b => b=a) ih).iff (by simp)

theorem minimum (n : Nat) : Observable (fun x : List A => n≤x.length) := by
  induction n with
  | zero => simpa using (fixed (A:=A) True)
  | succ n ih =>
    apply (headed (fun _ => True) ih).iff
    intro x
    cases x <;> simp [and_assoc]

theorem attach (u v : List A) (h : Observable p) :
    Observable (fun x => ∃ y, p y ∧ x=u++y++v) := by
  apply (((exact_word u).plus h).plus (exact_word v)).iff
  intro x
  constructor
  · rintro ⟨_,_,rfl,⟨_,y,rfl,rfl,k⟩,rfl⟩
    exact ⟨y,k,rfl⟩
  · rintro ⟨y,k,rfl⟩
    exact ⟨_,_,rfl,⟨_,_,rfl,rfl,k⟩,rfl⟩

end Observable
end
end GSH.Mixed.Cold
