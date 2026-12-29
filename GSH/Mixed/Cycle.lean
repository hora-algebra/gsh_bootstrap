module

public import GSH.Mixed.Inquiry
public import GSH.Avoider.Offers

@[expose] public section

/-!
One common transient and period for every block on a given
state space.  This includes all numerical outputs and all
unsettled readings.  There is no dependence on the alphabet
of block names or the subsequently chosen low modulus.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold

variable {S A : Type}

theorem duplicate (h : Listed S) (f : Nat → S) : ∃ i j, i<j ∧ f i=f j := by
  obtain ⟨l,hl⟩ := h
  have all (t : List S) (n : Nat) (p : ∀ i, n≤i → f i∈t) :
      ∃ i j, i<j ∧ f i=f j := by
    induction t generalizing n with
    | nil => have e := p n (Nat.le_refl n); simp at e
    | cons a t ih =>
      by_cases k : ∃ i, n≤i ∧ f i=a
      · obtain ⟨i,_,z⟩ := k
        by_cases u : ∃ j, i<j ∧ f j=a
        · obtain ⟨j,g,y⟩ := u; exact ⟨i,j,g,z.trans y.symm⟩
        apply ih (i+1)
        intro j r
        exact (List.mem_cons.mp (p j (by omega))).resolve_left (fun e => u ⟨j,r,e⟩)
      · apply ih n
        intro j r
        exact (List.mem_cons.mp (p j r)).resolve_left (fun e => k ⟨j,r,e⟩)
  exact all l 0 (fun i _ => hl _)

def advance (f : S → S) : Nat → S → S
  | 0 => id
  | n+1 => f ∘ advance f n

theorem advance_add (f : S → S) (n m : Nat) :
    advance f (n+m)=advance f m ∘ advance f n := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.add_succ,advance,advance,ih]; rfl

structure Cycle (S : Type) where
  start : Nat
  step : Nat
  positive : 0<step
  back : ∀ f : S → S, advance f start=advance f (start+step)

namespace Cycle

theorem exists_of (h : Listed S) : Nonempty (Cycle S) := by
  have a := arrows h h
  obtain ⟨i,j,lt,e⟩ := duplicate (arrows a a) (fun n f => advance f n)
  exact ⟨i,j-i,by omega,fun f => by rw [show i+(j-i)=j by omega]; exact congrFun e f⟩

variable (c : Cycle S)

theorem advance_step (f : S → S) {n : Nat} (large : c.start≤n) :
    advance f n=advance f (n+c.step) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le large
  rw [show c.start+k+c.step=c.start+c.step+k by omega,
    advance_add f c.start k,advance_add f (c.start+c.step) k,c.back f]

theorem advance_many (f : S → S) {n : Nat} (large : c.start≤n) (k : Nat) :
    advance f n=advance f (n+c.step*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact ih.trans (c.advance_step f (by omega))

theorem same (f : S → S) {n m w : Nat} (dn : c.start≤n) (dm : c.start≤m)
    (div : c.step ∣ w) (r : n%w=m%w) : advance f n=advance f m := by
  have left : ∃ t, advance f n=advance f (n+w*(m/w)) ∧ t=m/w := by
    obtain ⟨k,h⟩ := div
    exact ⟨m/w, by simpa only [h,Nat.mul_assoc] using c.advance_many f dn (k*(m/w)),rfl⟩
  have right : advance f m=advance f (m+w*(n/w)) := by
    obtain ⟨k,h⟩ := div
    simpa only [h,Nat.mul_assoc] using c.advance_many f dm (k*(n/w))
  have e1 := Nat.mod_add_div n w
  have e2 := Nat.mod_add_div m w
  obtain ⟨_,eq,_⟩ := left
  rw [eq,right,show n+w*(m/w)=m+w*(n/w) by omega]

theorem repeats (f : S → A → S) (u : List A) (s : S) (n : Nat) :
    (Avoider.power u n).foldl f s=advance (fun x => u.foldl f x) n s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [advance,Avoider.power,List.foldl_append,ih]; rfl

theorem block (f : S → A → S) (p u v : List A) (s : S) {n m w : Nat}
    (dn : c.start≤n) (dm : c.start≤m) (div : c.step ∣ w) (r : n%w=m%w) :
    (p++Avoider.power u n++v).foldl f s=(p++Avoider.power u m++v).foldl f s := by
  simp only [List.foldl_append,repeats,c.same (fun x => u.foldl f x) dn dm div r]

end Cycle
end GSH.Mixed.Cold
