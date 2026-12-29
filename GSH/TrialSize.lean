module

public import GSH.TrialBlock

@[expose] public section

/-!
Size choices for the trial lemma. The block count and the width are
both linear in the last parameter w. No asymptotic arithmetic library
is used.
-/

set_option autoImplicit false
namespace GSH.Trial
open Count

def Poly (f : Nat → Nat) := ∃ k : Nat, ∀ x : Nat, 1 ≤ x → f x ≤ (x+1)^k

namespace Poly
variable {f g : Nat → Nat}

theorem const (c : Nat) : Poly (fun _ => c) := by
  refine ⟨c,fun x hx => ?_⟩
  exact Nat.le_of_lt (Nat.lt_pow_self (by omega))

theorem var : Poly (fun x => x) := ⟨1,fun x _ => by simp⟩

theorem add (p : Poly f) (q : Poly g) : Poly (fun x => f x + g x) := by
  obtain ⟨a,p⟩ := p
  obtain ⟨b,q⟩ := q
  refine ⟨max a b + 1,fun x hx => ?_⟩
  have c := Nat.le_trans (p x hx) (Nat.pow_le_pow_right (Nat.succ_pos x) (Nat.le_max_left a b))
  have d := Nat.le_trans (q x hx) (Nat.pow_le_pow_right (Nat.succ_pos x) (Nat.le_max_right a b))
  rw [Nat.pow_succ']
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (show 2 ≤ x+1 by omega))
  rw [Nat.two_mul]
  exact Nat.add_le_add c d

theorem mul (p : Poly f) (q : Poly g) : Poly (fun x => f x * g x) := by
  obtain ⟨a,p⟩ := p
  obtain ⟨b,q⟩ := q
  refine ⟨a+b,fun x hx => ?_⟩
  rw [Nat.pow_add]
  exact Nat.mul_le_mul (p x hx) (q x hx)

theorem pow (p : Poly f) (d : Nat) : Poly (fun x => f x ^ d) := by
  obtain ⟨k,p⟩ := p
  refine ⟨k*d,fun x hx => ?_⟩
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left (p x hx) d

theorem beat (p : Poly f) (lo : Nat) : ∃ w, lo ≤ w ∧ f w < 2^w := by
  obtain ⟨k,p⟩ := p
  let r := k+lo+4
  let w := 2^r
  have b : r*r ≤ w := Size.square_le r (by unfold r; omega)
  have m : r < w := Nat.lt_pow_self (by decide)
  refine ⟨w,by unfold r at m; omega,?_⟩
  have t : w+1 ≤ 2^(r+1) := by rw [Nat.pow_succ]; unfold w at *; omega
  have a := Nat.le_trans (p w (by omega)) (Nat.pow_le_pow_left t k)
  rw [← Nat.pow_mul] at a
  apply Nat.lt_of_le_of_lt a
  apply Nat.pow_lt_pow_right (by decide)
  have e : k+2 ≤ r := by unfold r; omega
  have s := Nat.mul_le_mul_left (r+1) e
  grind

end Poly

def blocks (M w : Nat) := factor M*w

def totalSize (c M w : Nat) := (c+1)*blocks M w * span M w + 4

def requestsCount (A C c n : Nat) := (n * weightRange (n*A) + 1) * C * (c+1)

theorem parameters (A C c M : Nat) :
    ∃ w, startCount M ≤ w ∧ 4*(totalSize c M w + 1) ≤ 2^w ∧
      requestsCount A C c (totalSize c M w) < 2^w := by
  have p : Poly (totalSize c M) :=
    ((((Poly.const (c+1)).mul ((Poly.const (factor M)).mul Poly.var)).mul
      ((Poly.const 2).mul (((Poly.const M).mul Poly.var).add (Poly.const 1)))).add (Poly.const 4))
  have q := (Poly.const 4).mul (p.add (Poly.const 1))
  have u := (((p.mul (Poly.const A)).add (Poly.const 1)).pow 16).add (Poly.const 1)
  have r := (((p.mul u).add (Poly.const 1)).mul (Poly.const C)).mul (Poly.const (c+1))
  obtain ⟨w,lt,e⟩ := (q.add r).beat (startCount M)
  refine ⟨w,lt,?_⟩
  change 4 * (totalSize c M w + 1) + requestsCount A C c (totalSize c M w) < 2^w at e
  omega

end GSH.Trial
