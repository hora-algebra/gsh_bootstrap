module

public import GSH.Decision.Growth

@[expose] public section

set_option autoImplicit false
namespace GSH.Decision
variable {A Q : Type} {states : List Q} {alphabet : List A}
  {C : Machine A Q} {f g : Q → Q} {m n i j : Nat}

theorem act_add (f : Q → Q) (i j : Nat) (x : Q) :
    Nat.repeat f (i+j) x = Nat.repeat f j (Nat.repeat f i x) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg f ih

theorem iterate (C : Machine A Q) (w : Word A) (n : Nat) (x : Q) :
    move C (List.replicate n w).flatten x = Nat.repeat (move C w) n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ', List.flatten_append,List.flatten_singleton,move_append,ih]
    rfl

theorem ends_periodic (full : ∀ q, q ∈ states) (f : Q → Q) (x : Q) :
    ∃ d > 0, ∀ n, states.length≤n → ∀ k, Nat.repeat f (n+k*d) x = Nat.repeat f n x := by
  obtain ⟨i,j,lt,le,eq⟩ := collision full (fun n => Nat.repeat f n x)
  change Nat.repeat f i x = Nat.repeat f j x at eq
  have loop (m : Nat) (live : i≤m) : Nat.repeat f (m+(j-i)) x = Nat.repeat f m x := by
    calc
      _ = Nat.repeat f (j+(m-i)) x := by rw [show m+(j-i) = j+(m-i) by omega]
      _ = Nat.repeat f (i+(m-i)) x := by rw [act_add,act_add f i,eq]
      _ = _ := by rw [Nat.add_sub_of_le live]
  refine ⟨j-i,by omega,?_⟩
  intro n ready k
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul,←Nat.add_assoc,loop _ (by omega),ih]

def agrees (C : Machine A Q) (n : Nat) (u v w : Q → Q) :=
  C.accepts (w (Nat.repeat v n (u C.start))) ↔
  C.accepts (w (Nat.repeat v (n+1) (u C.start)))

theorem agrees_iff (C : Machine A Q) (x y z : Word A) (n : Nat) :
    agrees C n (move C x) (move C y) (move C z) ↔
      (C.lang (x ++ (List.replicate n y).flatten ++ z) ↔
       C.lang (x ++ (List.replicate (n+1) y).flatten ++ z)) := by
  unfold agrees
  rw [←iterate,←iterate]
  simp only [Machine.lang,Machine.run,List.foldl_append,move]

end GSH.Decision
