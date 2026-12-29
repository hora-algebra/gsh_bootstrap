module

public import GSH.Mixed.Geom.Suffix

@[expose] public section

/-! Relative right-list ranks and names transfer literally. -/
set_option autoImplicit false
namespace GSH.Recall.Line
open scoped Classical
noncomputable section
variable {P Q : Line} {a b x z δ g p q n i k : Nat}

theorem rank_none (T : Nat) (off : ∀ i, i<a → P.site i → P.clock δ i<T) :
    P.rank δ T a = 0 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [rank_succ,ih (fun i le => off i (by omega)),
      ite_eq_right (fun h => Nat.not_le_of_gt (off a (by omega) h.1) h.2),Nat.add_zero]

theorem rank_at (h : P.Measured δ g) (site : P.site b) (live : b<P.bound) (o : a≤b) :
    P.rank δ (P.clock δ b) a = 0 := by
  apply rank_none
  intro i old si
  have := h.gap (show i<b by omega) live si site
  have := h.positive
  omega

theorem rank_past (high : P.clock δ a < k) : P.rank δ k a = 0 := by
  exact rank_none _ (fun i lt _ => Nat.lt_of_le_of_lt (P.ordered δ (Nat.le_of_lt lt)) high)

variable (le : a≤P.bound)
include le

theorem rank_suffix (δ k x : Nat) :
    P.rank δ (P.clock δ a+k) (a+x) =
      P.rank δ (P.clock δ a+k) a + (P.suffix a).rank δ k x := by
  induction x with
  | zero => rfl
  | succ x ih =>
    rw [←Nat.add_assoc,rank_succ,rank_succ,ih,clock_suffix le,Nat.add_assoc]
    simp only [Nat.add_le_add_iff_left]
    rfl

theorem visible_suffix (δ q x : Nat) :
    P.Visible δ (a+q) (a+x) ↔ (P.suffix a).Visible δ q x := by
  have := bound_suffix le
  constructor
  · intro h
    have := h.live
    have := h.after
    have z := h.close
    rw [clock_suffix le,clock_suffix le] at z
    exact ⟨by omega,h.valid,by omega,by omega⟩
  · intro h
    have := h.live
    have := h.after
    have := h.close
    exact ⟨by omega,h.valid,by omega,by rw [clock_suffix le,clock_suffix le]; omega⟩

theorem slot_suffix (m : P.Measured δ g) (site : P.site (a+q))
    (live : a+q<P.bound) (x : Nat) :
    P.slot δ (a+q) (a+x) = (P.suffix a).slot δ q x := by
  have z := rank_at m site live (show a≤a+q by omega)
  rw [clock_suffix le] at z
  rw [slot,slot,clock_suffix le,rank_suffix le,z,Nat.zero_add]

theorem name_rank_suffix (m : P.Measured δ g) (x y : Nat) :
    P.rank δ (P.clock δ (a+x)+1000*δ) (a+y) =
      (P.suffix a).rank δ ((P.suffix a).clock δ x+1000*δ) y := by
  rw [clock_suffix le,Nat.add_assoc,rank_suffix le]
  have := m.pos
  rw [rank_past (by omega),Nat.zero_add]

theorem names_suffix (m : P.Measured δ g) (x y : Nat) (r : Name) :
    P.Names δ (a+x) (a+y) r ↔ (P.suffix a).Names δ x y r := by
  have stop := bound_suffix le
  have step := step_suffix le x r.count
  constructor
  · intro h
    have := h.alive
    have := h.before
    have min := h.minCost
    have max := h.maxCost
    rw [step,clock_suffix le,clock_suffix le] at min max
    have ordinal := h.ordinal
    rw [step,name_rank_suffix le m] at ordinal
    exact ⟨by omega,h.isSite,by omega,by omega,by omega,ordinal⟩
  · intro h
    have := h.alive
    have := h.before
    have := h.minCost
    have := h.maxCost
    refine ⟨by omega,h.isSite,by omega,?_,?_,?_⟩
    · rw [step,clock_suffix le,clock_suffix le]; omega
    · rw [step,clock_suffix le,clock_suffix le]; omega
    · rw [step,name_rank_suffix le m,h.ordinal]

end
end GSH.Recall.Line
