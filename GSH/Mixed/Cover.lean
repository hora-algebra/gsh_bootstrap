module

public import GSH.Mixed.Fringe
public import GSH.Mixed.Gap

@[expose] public section

/-!
Joining arbitrary authorized low placements through the high
regions. Both ends, overlapping powers and the zero-length word
are included in the same recursion.
-/
set_option autoImplicit false
namespace GSH.Mixed.Layout
open Barrier
variable {g : RawScale} {N : Nat} {W : Layout g N}
  {p q l r x : Nat} {a b : Barrier} {xs ys : List Barrier}

theorem next_demand (givenA : a.Sized g N) (givenB : b.Sized g N)
    (ordered : Ordered g a b) (space : a.bulky ∧ b.bulky ∨ Separate g a b)
    (placed : (Region.low a).Fits g l r) :
    Ahead g N r ((Region.low a).need g N) (some b) := by
  have := g.big
  have := g.thick
  have := givenA.thick
  simp only [Ahead,Region.Access,Region.Fits,Region.need] at placed ⊢
  rcases space with ⟨ha,hb⟩ | apart
  · rw [ite_eq_left ha,ite_eq_left hb]
    unfold Ordered at ordered
    exact ⟨Or.inr (by omega),fun l r span => by omega⟩
  · have := apart.forward givenA givenB ordered
    constructor
    · split <;> omega
    · intro j k next
      split <;> omega

namespace Selected
variable (s : W.Selected W.barriers xs)
include s

theorem beginning : Ahead g N 0 0 xs.head? := by
  have := g.gap
  have := g.thick
  cases xs with
  | nil => exact ⟨Or.inr rfl,Nat.zero_le _⟩
  | cons b bs =>
    have ok : b ∈ W.barriers ∧ (b.bulky=false → _) := s.good b List.mem_cons_self
    simp only [List.head?_cons,Ahead,Region.Access,Region.Fits]
    constructor
    · split
      · exact Or.inl trivial
      · rename_i no
        have far := (ok.2 (by cases h : b.bulky <;> simp_all)).1
        unfold Exterior at far
        omega
    · intro l r span
      omega

theorem next (inside : (a::ys).Sublist xs) (placed : (Region.low a).Fits g l r) :
    Ahead g N r ((Region.low a).need g N) ys.head? := by
  have was : a ∈ xs := inside.subset List.mem_cons_self
  have bounds := s.bounds was
  cases ys with
  | nil =>
    have := g.thick
    have := bounds.within
    have ok : a ∈ W.barriers ∧ (a.bulky=false → _) := s.good a was
    simp only [List.head?_nil,Ahead,Region.need,Region.Fits] at placed ⊢
    refine ⟨Or.inl (by omega),?_⟩
    cases h : a.bulky with
    | true => simp; omega
    | false =>
      have far := (ok.2 h).1
      unfold Exterior at far
      simp; omega
  | cons b bs =>
    have bb := s.bounds (a:=b) (inside.subset (by simp))
    have order := (List.pairwise_cons.mp (s.original_order.sublist inside)).1 b List.mem_cons_self
    have space := (List.pairwise_cons.mp (s.spaced.sublist inside)).1 b List.mem_cons_self
    exact next_demand bounds bb order space placed

theorem corner_bound (inside : ys.Sublist xs) : corner N ys.head? ≤ N := by
  cases ys with
  | nil => exact Nat.le_refl _
  | cons a tail =>
    have b := s.bounds (a:=a) (inside.subset List.mem_cons_self)
    have := b.within
    have := b.thick
    change a.lo ≤ N
    omega

theorem empty (inside : ys.Sublist xs) (past : ∀ a, a ∈ xs → a.hi ≤ x ∨ a ∈ ys) :
    ∀ a, a ∈ xs → a.hi ≤ x ∨ corner N ys.head? ≤ a.lo := by
  intro b used
  rcases past _ used with complete|pending
  · exact Or.inl complete
  right
  cases ys with
  | nil => contradiction
  | cons a tail =>
    change a.lo ≤ b.lo
    rcases List.mem_cons.mp pending with eq|pending
    · exact eq ▸ Nat.le_refl _
    have order := (List.pairwise_cons.mp (s.original_order.sublist inside)).1 b pending
    have az := s.bounds (a:=a) (inside.subset List.mem_cons_self)
    exact Nat.le_of_lt (az.increasing (s.bounds used) order).1

theorem route (ys : List Barrier) {x p q : Nat}
    (inside : ys.Sublist xs)
    (past : ∀ a, a ∈ xs → a.hi ≤ x ∨ a ∈ ys)
    (ahead : Ahead g N p q ys.head?) (paid : x ≤ p+g.exposure)
    (prev : p ≤ x+5*g.G) (need : q ≤ x+13*g.G) (point : x ≤ corner N ys.head? +2*g.d) : W.Route p q := by
  have limit := s.corner_bound inside
  have barren := s.empty inside past
  apply bridge limit (fun _ a b => s.clear barren limit a b) _ ahead paid prev need
  intro i j later short
  cases ys with
  | nil =>
    change N ≤ i+50*g.G+g.exposure at short
    exact .done later.1 later.2 (by unfold RawScale.limit; omega)
  | cons a tail =>
    change a.lo ≤ i+50*g.G+g.exposure at short
    have member := inside.subset (show a ∈ a::tail from List.mem_cons_self)
    have bounds := s.bounds member
    have := bounds.within
    have := g.thick
    refine .step (s.good _ member) later.1 ?_ ?_
    · intro l r fits
      have := later.2 l r fits
      unfold RawScale.limit
      simp only [Region.Fits] at fits
      omega
    · intro l r fits
      have ready := s.next inside fits
      have readyTail : tail.Sublist xs :=
        ((List.Sublist.refl tail).cons a).trans inside
      refine route tail (x:=a.hi) readyTail ?_ ready ?_ ?_ ?_ ?_
      · intro b used
        rcases past b used with complete|pending
        · change x ≤ a.lo + 2*g.d at point
          have := bounds.thick
          exact Or.inl (by omega)
        rcases List.mem_cons.mp pending with eq|more
        · exact Or.inl (by simp [eq])
        · exact Or.inr more
      · simp only [Region.Fits] at fits
        omega
      · simp only [Region.Fits] at fits
        omega
      · have := g.big
        simp only [Region.need]
        split <;> omega
      · cases tail with
        | nil => change a.hi ≤ N+2*g.d; omega
        | cons b bs =>
          exact (List.pairwise_cons.mp (s.original_order.sublist inside)).1 b
            List.mem_cons_self
termination_by ys.length
decreasing_by simp_all only [List.length_cons]; omega

end Selected

/-- A geometric layout provides a route through every placement
chosen successively inside its offered regions. -/
theorem cover (W : Layout g N) : W.Route 0 0 := by
  obtain ⟨xs,s⟩ := W.maximal
  exact s.route xs (x:=0) (List.Sublist.refl _) (fun _ used => Or.inr used)
    s.beginning (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
end GSH.Mixed.Layout
