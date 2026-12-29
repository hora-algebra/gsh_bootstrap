module

public import GSH.Mixed.Geom.PastRank

@[expose] public section

/-! Move a finite chart to the origin of a receiving suffix.
No hypothesis on the earlier clock, earlier scalar positions, or
earlier compulsory bits enters any cost or rank comparison. -/
set_option autoImplicit false
namespace GSH.Recall
open scoped Classical
noncomputable section

variable {a b x z δ g p q n i k : Nat} {F : Nat → Bool}

theorem first_suffix (F : Nat → Bool) (le : a≤b) (x : Nat) :
    first F b (a+x) = a+first (fun i => F (a+i)) (b-a) x := by
  have c := search F b (a+x)
  have d := search (fun i => F (a+i)) (b-a) x
  have := c.lower
  have := d.lower
  have := c.upper
  have := d.upper
  apply Nat.le_antisymm
  · by_cases h : first (fun i => F (a+i)) (b-a) x < b-a
    · exact c.least _ (by omega) (by omega) (d.yes h)
    · omega
  · by_cases h : first F b (a+x) < b
    · have hit := c.yes h
      have y : F (a+(first F b (a+x)-a)) := by
        rw [Nat.add_sub_of_le (by omega)]; exact hit
      have := d.least (first F b (a+x)-a) (by omega) (by omega) y
      omega
    · omega

namespace Line
variable (P : Line)

def suffix (a : Nat) : Line where
  bound := P.bound-a
  site i := P.site (a+i)
  post i := P.post (a+i)
  marked := by intro i hi; exact P.marked _ (by omega)
  theta i := P.theta (a+i)-a
  mono := by
    intro i j lt
    exact Nat.sub_le_sub_right (P.mono (Nat.add_le_add_left lt a)) _
  ahead := by intro i; have := P.ahead (a+i); omega
  delay := P.delay

theorem suffix_measured (h : P.Measured δ g) (a : Nat) : (P.suffix a).Measured δ g := by
  refine ⟨h.positive,h.order,h.delay,?_,?_,?_⟩
  · intro i
    have := h.front (a+i)
    change P.theta (a+i)-a ≤ _
    omega
  · intro i j lt live f₁ f₂
    change j<P.bound-a at live
    have := h.spaced (a+i) (a+j) (by omega) (by omega) f₁ f₂
    omega
  · intro i j lt live f₁ f₂
    change j<P.bound-a at live
    have := h.huge (a+i) (a+j) (by omega) (by omega) f₁ f₂
    omega

variable {P}

theorem theta_suffix (P : Line) (a i : Nat) :
    P.theta (a+i) = a + (P.suffix a).theta i := by
  have := P.ahead (a+i)
  change _=a+(P.theta (a+i)-a)
  omega

theorem bound_suffix (le : a≤P.bound) : P.bound=a+(P.suffix a).bound :=
  (Nat.add_sub_of_le le).symm

variable (le : a≤P.bound)
include le

theorem pick_suffix (x : Nat) : P.pick (a+x) = a+(P.suffix a).pick x :=
  first_suffix _ le _

theorem force_suffix (x : Nat) : P.force (a+x) = a+(P.suffix a).force x := by
  unfold force
  rw [Nat.add_assoc]
  exact first_suffix _ le _

theorem probe_suffix (x : Nat) : P.probe (a+x) = a+(P.suffix a).probe x := by
  rw [probe,theta_suffix,pick_suffix le]
  rfl

theorem ordinary_suffix (x : Nat) :
    P.ordinary (a+x) = a+(P.suffix a).ordinary x := by
  rw [ordinary,probe_suffix le,Nat.add_assoc,pick_suffix le]
  rfl

theorem next_suffix (x : Nat) : P.next (a+x) = a+(P.suffix a).next x := by
  rw [next,next,ordinary_suffix le,force_suffix le]
  have := bound_suffix le
  split <;> split <;> omega

theorem step_suffix (x n : Nat) :
    P.chart.step (a+x) n = a + (P.suffix a).chart.step x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change P.next (P.chart.step (a+x) n) = a+(P.suffix a).next _
    rw [ih,next_suffix le]

theorem fewer_suffix (x n q : Nat) :
    P.Fewer (a+x) n (a+q) ↔ (P.suffix a).Fewer x n q := by
  unfold Fewer
  exact not_congr (exists_congr (fun i => by rw [step_suffix le,bound_suffix le]; omega))

theorem tick_suffix (δ x : Nat) : P.tick δ (a+x) = (P.suffix a).tick δ x := by
  rw [tick,tick,pick_suffix le]
  have := bound_suffix le
  split <;> split <;> omega

theorem clock_suffix (δ x : Nat) :
    P.clock δ (a+x) = P.clock δ a + (P.suffix a).clock δ x := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [←Nat.add_assoc,clock_succ,clock_succ,ih,tick_suffix le,Nat.add_assoc]

end Line
end
end GSH.Recall
