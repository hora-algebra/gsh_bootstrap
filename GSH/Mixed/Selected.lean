module

public import GSH.Mixed.Program

@[expose] public section

/-!
Mark the nth genuine destination in a fixed look-ahead test. A
distinguished mark can be kept while another gap is quantified.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open scoped Classical
noncomputable section
variable {A : Type}

namespace Bilateral
variable {p q : List A → List A → Prop}

/-- A second mark strictly to the left of the current mark.
Notice that the earlier query has the entire suffix available. -/
theorem earlier (test : Bilateral p) :
    Bilateral (fun x y => ∃ a b, x=a++b ∧ b≠[] ∧ p a (b++y)) := by
  obtain ⟨C,h⟩ := test
  let values (s : C.State) (x : List A) := ∃ a b : List A,
    x=a++b ∧ b≠[] ∧ p a (b++C.applyTo s)
  have fin : Observable (fun x s => values s x) := by
    apply Observable.families C.small
    intro s
    apply gap (p:=fun a b => b≠[] ∧ p a (b++C.applyTo s))
    have last : Observable (fun b : List A => b≠[]) := by
      let D : Capsule A := ⟨Bool,PacketSpec.bools,false,fun _ _ => true⟩
      refine ⟨D,?_⟩
      intro x y e
      cases x <;> cases y <;> simp only [Capsule.read_nil,Capsule.read_cons,D] at e ⊢ <;> simp_all
    refine two (right last) ?_ And
    refine ⟨C.capture,?_⟩
    intro x y z w e f
    rw [Capsule.capture_read,Capsule.capture_read] at e f
    exact h (congrFun e _) (by rw [C.read_append,C.read_append,f])
  have same (x y : List A) :
      values (C.read y) x=(∃ a b, x=a++b ∧ b≠[] ∧ p a (b++y)) := by
    unfold values
    congr 1
    funext a
    congr 1
    funext b
    rw [h (x:=a) rfl (show C.read (b++C.applyTo (C.read y))=C.read (b++y) by
      rw [C.read_append,C.read_append,Capsule.on_read])]
  have g := two (left fin) (right (Observable.of_read C)) (fun f s => f s)
  simpa only [same] using g

theorem first (test : Bilateral p) :
    Bilateral (fun x y => p x y ∧ ¬ ∃ a b, x=a++b ∧ b≠[] ∧ p a (b++y)) :=
  test.two test.earlier (fun a b => a ∧ ¬b)

def more (p : List A → List A → Prop) : Nat → List A → List A → Prop
  | 0,x,y => p x y
  | n+1,x,y => p x y ∧ ∃ a b, x=a++b ∧ b≠[] ∧ more p n a (b++y)

def At (p : List A → List A → Prop) (n : Nat) (x y : List A) :=
  more p n x y ∧ ¬more p (n+1) x y

theorem many (test : Bilateral p) (n : Nat) : Bilateral (more p n) := by
  induction n with
  | zero => exact test
  | succ n ih => exact test.two ih.earlier And

theorem at_index (test : Bilateral p) (n : Nat) : Bilateral (At p n) :=
  (test.many n).two (test.many (n+1)) (fun a b => a ∧ ¬b)

theorem present {n : Nat} {x y : List A} (h : more p n x y) : p x y := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem incomparable {n : Nat} {x y z : List A} (mid : y≠[])
    (h : At p n x (y++z)) (g : At p n (x++y) z) : False :=
  g.2 ⟨present g.1,x,y,rfl,mid,h.1⟩

theorem unique {n : Nat} {x y z w : List A} (e : x++y=z++w)
    (h : At p n x y) (g : At p n z w) : x=z ∧ y=w := by
  rcases List.append_eq_append_iff.mp e with ⟨t,a,b⟩|⟨t,a,b⟩
  · by_cases same : t=[]
    · simp_all
    subst z y
    exact (incomparable same h g).elim
  · by_cases same : t=[]
    · simp_all
    subst x w
    exact (incomparable same g h).elim

end Bilateral
end
end GSH.Mixed.Cold
