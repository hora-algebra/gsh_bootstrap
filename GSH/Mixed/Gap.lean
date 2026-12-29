module

public import GSH.Mixed.Regions

@[expose] public section

/-!
Fill a gap by high bands. This argument allows negative separation
of consecutive large powers. In that case it retreats to the
short-gap continuation without making any new choice.
-/
set_option autoImplicit false
namespace GSH.Mixed.Layout
open Barrier
variable {g : RawScale} {N : Nat} {W : Layout g N}
  {p q x y : Nat} {next : Option Barrier}

def corner (N : Nat) : Option Barrier → Nat
  | none => N
  | some a => a.lo

def Ahead (g : RawScale) (N p q : Nat) : Option Barrier → Prop
  | none => (p < N ∨ p=0) ∧ q ≤ N
  | some a =>
      (Region.low a).Access g p ∧
      ∀ l r, (Region.low a).Fits g l r → p<l ∧ q≤l

theorem ahead_long (early : p+4*g.G ≤ corner N next) (ready : q ≤ corner N next) :
    Ahead g N p q next := by
  have := g.gap
  have := g.big
  cases next with
  | none =>
    simp only [Ahead,corner] at *
    exact ⟨Or.inl (by omega),ready⟩
  | some a =>
    simp only [Ahead,corner,Region.Access,Region.Fits] at *
    constructor
    · split <;> omega
    · intro l r h
      omega

/-- The numerical inequalities after one high leave room for
every later high and for the next low, whether large or small.
The continuation sees only the new start and receiving demand. -/
theorem bridge {x p q : Nat}
    (endBound : corner N next ≤ N)
    (clear : ∀ t, x+13*g.G ≤ t → t+33*g.G ≤ corner N next →
      W.Offers (.high t))
    (continueAt : ∀ i j, Ahead g N i j next →
      corner N next ≤ i+50*g.G+g.exposure → W.Route i j)
    (old : Ahead g N p q next)
    (paid : x ≤ p+g.exposure)
    (prev : p ≤ x+5*g.G)
    (needs : q ≤ x+13*g.G) : W.Route p q := by
  by_cases short : corner N next ≤ x+50*g.G
  · exact continueAt p q old (by omega)
  have pos := g.gap
  let t := x+13*g.G
  have high := clear t (by omega) (by omega)
  refine .step high (show p≤t by omega) ?_ ?_
  · intro l r fits
    unfold RawScale.limit
    change t+8*g.G≤l ∧ l=r ∧ r≤t+12*g.G at fits
    omega
  · intro l r fits
    change t+8*g.G≤l ∧ l=r ∧ r≤t+12*g.G at fits
    change W.Route r (t+20*g.G)
    apply bridge (x:=x+20*g.G) endBound _ continueAt
      (ahead_long (by omega) (by omega)) (by omega) (by omega) (by omega)
    exact fun z l' h' => clear z (by omega) h'
termination_by corner N next-x
decreasing_by omega

end GSH.Mixed.Layout
