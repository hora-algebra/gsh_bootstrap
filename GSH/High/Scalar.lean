module

public import GSH.High.Clock
public import GSH.High.Layout

@[expose] public section

/-!
The scalar at unit scale. The mode is data common to both sides
of a tag. In the extended mode each side must have a mate giving
an exact zero sum. Nonnegativity of all diagonal sums then forces
the actual sum to be zero as well.
-/
set_option autoImplicit false
namespace GSH.High
open GSH.Mix.Tiles

def scalar (P : Int) (T : Tile) := max 0 (T.start+P-1)
def mode (P : Int) (T : Tile) := decide (T.start+P≤0)
def summand (P : Int) (T : Tile) (tail : Bool) :=
  T.start+P-1+if tail then T.extra else 0

variable {P x a y : Int} {w : Grid} {T : Tile} {tail : Bool}

theorem scalar_bounds (valid : Valid P (10000000*P) w) :
    0≤scalar P (w 0) ∧ scalar P (w 0)<P ∧
    0<(w 0).finish P ∧ (w 0).finish P≤P+1 := by
  have := valid.pos
  have := valid.bit 0
  have := valid.inside 0
  unfold Tile.contains Tile.finish at *
  unfold scalar
  omega

theorem scalar_error (valid : Valid P (10000000*P) w)
    (near : -P≤x ∧ x≤0) (loc : 0≤a ∧ a≤P)
    (copy : w (x+a)=T.move a) (right : y=summand P T tail) :
    ∃ e, -10≤e ∧ e≤10 ∧ scalar P (w 0)=(a+y+e)%P := by
  have pos := valid.pos
  obtain ⟨k,e,eq,lo,hi⟩ := valid.drift (x:=0) (y:=x+a) (by omega)
  have bit := valid.bit (x+a)
  have start := valid.bounds 0
  rw [copy] at eq bit
  simp only [Tile.move] at eq bit
  let t := scalar P (w 0)
  let err := t-(a+y)-k*P
  have good : -10≤err ∧ err≤10 := by
    unfold err t scalar
    unfold summand at right
    split at right <;> omega
  refine ⟨err,good.1,good.2,?_⟩
  rw [show a+y+err=t+(-k)*P by unfold err;rw [Int.neg_mul];omega,
      Int.add_mul_emod_self_right]
  exact (Int.emod_eq_of_lt (scalar_bounds valid).1 (scalar_bounds valid).2.1).symm

theorem scalar_agree (valid : Valid P (10000000*P) w)
    (copy : w (x+a)=T.move a) (right : y=summand P T tail)
    (low : 0≤a+y) (high : a+y<P) (zero : tail=true → a+y=0) :
    w 0=T.move a ∧ a+y=scalar P (w 0) ∧ (w 0).finish P=T.finish P+a := by
  have bit := valid.bit (x+a)
  have pos := valid.pos
  rw [copy] at bit
  simp only [Tile.move] at bit
  have same : w 0=T.move a := by
    rw [←copy]
    apply valid.same
    rw [copy]
    unfold Tile.contains Tile.finish
    simp only [Tile.move]
    cases tail <;> simp only [summand,Bool.false_eq_true,ite_false,ite_true] at right <;> omega
  rw [same]
  simp only [scalar,Tile.move,Tile.finish,true_and]
  cases tail <;> simp only [summand,Bool.false_eq_true,ite_false,ite_true] at right <;>
    simp only [Bool.false_eq_true,true_implies] at zero <;> omega

theorem scalar_supply (valid : Valid P (10000000*P) w)
    (target : a+y=scalar P (w 0)) (choice : tail=mode P (w 0))
    (copy : w 0=T.move a) :
    y=summand P T tail ∧ (tail=true → a+y=0) := by
  have bit := valid.bit 0
  have bound := valid.inside 0
  rw [copy] at choice target bit bound
  simp only [mode, Tile.move, scalar, Tile.contains, Tile.finish] at choice target bit bound
  cases tail with
  | false =>
    have decision : ¬ T.start + a + P ≤ 0 := by
      intro h
      simp [h] at choice
    have nonneg : 0 ≤ T.start + a + P - 1 := by omega
    rw [Int.max_eq_right nonneg] at target
    constructor
    · simp [summand]
      omega
    · intro impossible
      cases impossible
  | true =>
    have decision : T.start + a + P ≤ 0 := by
      by_cases h : T.start + a + P ≤ 0
      · exact h
      · simp [h] at choice
    have nonpos : T.start + a + P - 1 ≤ 0 := by omega
    rw [Int.max_eq_left nonpos] at target
    constructor
    · simp [summand]
      omega
    · intro _
      exact target


namespace Layout
variable {A E : Type} {n k : Nat} {τ : Int}
variable (F : Layout A E n τ k)

def Left (tail : Bool) (t : F.Tag) (a : Int) :=
  F.L t a ∧ (tail=true → ∃ y v, F.R t y v ∧ a+y=0)

def Right (tail : Bool) (t : F.Tag) (y : Int) (v : Nat → Int) :=
  F.R t y v ∧ (tail=true → ∃ a, F.L t a ∧ a+y=0)

theorem sum_zero {t : F.Tag} {v : Nat → Int} (h : F.Left tail t a)
    (g : F.Right tail t y v) (e : tail=true) : a+y=0 := by
  obtain ⟨b,_,u,z⟩ := h.2 e
  obtain ⟨j,w,hj⟩ := g.2 e
  have := (F.agree h.1 g.1).1
  have := (F.agree w u).1
  omega

theorem agreed {t : F.Tag} {v : Nat → Int} (h : F.Left tail t a)
    (g : F.Right tail t y v) (valid : Valid F.N (10000000*F.N) w)
    (copy : w (x+a)=T.move a) (right : y=summand F.N T tail) :
    w 0=T.move a ∧ a+y=scalar F.N (w 0) ∧
      (w 0).finish F.N=T.finish F.N+a := by
  have diag := F.agree h.1 g.1
  exact scalar_agree valid copy right diag.1 diag.2.1 (F.sum_zero h g)

theorem supply {t : F.Tag} {v : Nat → Int} (h : F.L t a) (g : F.R t y v)
    (valid : Valid F.N (10000000*F.N) w) (target : a+y=scalar F.N (w 0))
    (choice : tail=mode F.N (w 0)) (copy : w 0=T.move a) :
    y=summand F.N T tail ∧ F.Left tail t a ∧ F.Right tail t y v := by
  obtain ⟨e,z⟩ := scalar_supply valid target choice copy
  exact ⟨e,⟨h,fun u => ⟨y,v,g,z u⟩⟩,g,fun u => ⟨a,h,z u⟩⟩

end Layout
end GSH.High

