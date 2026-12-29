module

public import GSH.Mix.Independent

@[expose] public section

/-!
Finite binary-code pattern families. The number of coordinates is
polynomial in the number of code bits, with an absolute exponent.
-/

set_option autoImplicit false
set_option exponentiation.threshold 500
namespace GSH.Mix.Patterns

variable {A B : Type} {H n : Nat} {P : A → Prop}

def All (P : A → Prop) (l : List A) := ∀ a, a ∈ l → P a

theorem combine {D : Type} {Q : B → Prop} (f : A → B → D) (a : Small P n) (b : Small Q H) :
    Small (fun t => ∃ x y, P x ∧ Q y ∧ f x y = t) (n*H) := by
  have step := a.bind (r := fun x t => ∃ y, Q y ∧ f x y=t) (fun x _ => b.image (f x))
  apply step.implies
  rintro t ⟨x,y,hx,hy,eq⟩
  exact ⟨x,hx,y,hy,eq⟩

theorem exact_lists (a : Small P H) (k : Nat) :
    Small (fun l : List A => l.length=k ∧ All P l) (H^k) := by
  induction k with
  | zero =>
    rw [Nat.pow_zero]
    apply Small.unique
    intro x y hx hy
    exact (List.length_eq_zero_iff.mp hx.1).trans (List.length_eq_zero_iff.mp hy.1).symm
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_comm]
    apply (combine List.cons a ih).implies
    rintro (_ | ⟨x,xs⟩) ⟨len,all⟩
    · simp at len
    · rw [List.length_cons] at len
      exact ⟨x,xs,all x (by simp),⟨by omega,fun y hy => all y (by simp [hy])⟩,rfl⟩

theorem bounded_lists (a : Small P H) (k : Nat) :
    Small (fun l : List A => l.length≤k ∧ All P l) ((H+1)^k) := by
  induction k with
  | zero =>
    rw [Nat.pow_zero]
    apply Small.unique
    intro x y hx hy
    have x0 := hx.1
    have y0 := hy.1
    exact (List.length_eq_zero_iff.mp (show x.length=0 by omega)).trans
      (List.length_eq_zero_iff.mp (show y.length=0 by omega)).symm
  | succ k ih =>
    have empty : Small (fun l : List A => l=[]) 1 :=
      Small.unique (fun _ _ a b => a.trans b.symm)
    have extras := empty.or (combine List.cons a ih)
    have pos := Nat.pow_pos (show 0<H+1 by omega) (n := k)
    have bound : 1+H*(H+1)^k ≤ (H+1)^(k+1) := by
      rw [Nat.pow_succ,Nat.mul_comm ((H+1)^k),Nat.add_mul,Nat.one_mul]
      omega
    apply (extras.mono bound).implies
    rintro (_ | ⟨x,xs⟩) ⟨len,all⟩
    · exact Or.inl rfl
    · rw [List.length_cons] at len
      exact Or.inr ⟨x,xs,all x (by simp),⟨by omega,fun y hy => all y (by simp [hy])⟩,rfl⟩

abbrev Test (B : Type) := List (B × Bool)
abbrev SetOfTests (B : Type) := List (Test B)

def allowed (l : SetOfTests B) := l.length=14 ∧ All (fun p => p.length≤28) l

theorem test_count (bits : Small (fun _ : B => True) H) :
    Small (@allowed B) ((2*H+1)^392) := by
  have bool : Small (fun _ : Bool => True) 2 := by
    refine ⟨[true,false],by simp,?_⟩
    intro x _
    cases x <;> simp
  have all : Small (fun _ : B × Bool => True) (2*H) := by
    apply (combine (fun y x => (x,y)) bool bits).implies
    exact fun t _ => ⟨t.2,t.1,trivial,trivial,rfl⟩
  have tests : Small (fun p : Test B => p.length≤28) ((2*H+1)^28) :=
    (bounded_lists all 28).implies (fun _ h => ⟨h,fun _ _ => trivial⟩)
  rw [show (392:Nat)=28*14 by decide,Nat.pow_mul]
  exact exact_lists tests 14


structure Codes (A B : Type) where
  bit : A → B → Bool
  different : ∀ x y, x≠y → ∃ i, bit x i ≠ bit y i

namespace Codes
variable (q : Codes A B)

def accepts (p : Test B) (x : A) := ∀ i, i ∈ p → q.bit x i.1 = i.2

theorem pick (x : A) (l : List A) :
    ∃ p : Test B, p.length ≤ l.length ∧ q.accepts p x ∧
      ∀ y, y ∈ l → q.accepts p y → y=x := by
  induction l with
  | nil => exact ⟨[],by simp,by simp [accepts],by simp⟩
  | cons y ys ih =>
    obtain ⟨p,len,yes,only⟩ := ih
    by_cases eq : x=y
    · refine ⟨p,by rw [List.length_cons]; omega,yes,?_⟩
      intro z hz h
      rcases List.mem_cons.mp hz with same | tail
      · exact same.trans eq.symm
      · exact only z tail h
    · obtain ⟨i,diff⟩ := q.different x y eq
      refine ⟨(i,q.bit x i)::p,by simp [len],?_,?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with same | tail
        · subst z
          rfl
        · exact yes z tail
      · intro z hz h
        rcases List.mem_cons.mp hz with same | tail
        · subst z
          exact False.elim (diff (h (i,q.bit x i) (by simp)).symm)
        · exact only z tail (fun a ha => h a (by simp [ha]))

open Classical in
noncomputable def index (x : A) : SetOfTests B → Option Nat
  | [] => none
  | p :: ps => if q.accepts p x then some ps.length else index x ps

theorem assign {pool : List A} (cap : pool.length≤28)
    (l : List A) (nd : l.Nodup) (inside : ∀ x, x ∈ l → x ∈ pool) :
    ∃ tests : SetOfTests B, tests.length=l.length ∧ All (fun p => p.length≤28) tests ∧
     (∀ y, y ∈ pool → y ∉ l → q.index y tests=none) ∧
     (∀ i, i < l.length → ∃ x, x ∈ l ∧ q.index x tests = some i) := by
  classical
  induction l with
  | nil => exact ⟨[],rfl,by simp [All],by simp [index],by simp⟩
  | cons x xs ih =>
    obtain ⟨skip,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨ps,size,lens,absent,found⟩ := ih tail (fun y hy => inside y (by simp [hy]))
    obtain ⟨p,len,yes,only⟩ := q.pick x pool
    refine ⟨p::ps,by simp [size],?_,?_,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with same | mem
      · subst a
        omega
      · exact lens a mem
    · intro y hy nm
      have miss : ¬q.accepts p y := fun hit => nm (List.mem_cons.mpr
        (Or.inl (only y hy hit)))
      rw [index,ite_eq_right miss]
      exact absent y hy (fun h => nm (List.mem_cons.mpr (Or.inr h)))
    · intro i hi
      rw [List.length_cons] at hi
      by_cases eq : i=xs.length
      · refine ⟨x,by simp,?_⟩
        rw [index,ite_eq_left yes,eq,size]
      · obtain ⟨y,mem,spot⟩ := found i (by omega)
        have yy := inside y (by simp [mem])
        have miss : ¬q.accepts p y := fun hit => skip ((only y yy hit) ▸ mem)
        refine ⟨y,by simp [mem],?_⟩
        rw [index,ite_eq_right miss,spot]

end Codes
end GSH.Mix.Patterns

