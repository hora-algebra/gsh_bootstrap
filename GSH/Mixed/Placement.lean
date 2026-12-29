module

public import GSH.Mixed.Pads

@[expose] public section

/-!
Geometric consequences of the count split and of a placement
within 4 P₀ d of the high origin.
-/
set_option autoImplicit false
namespace GSH.Mixed
open GSH.High GSH.Avoider
open scoped Classical
noncomputable section

namespace Raw
variable {α : Type} {g : RawScale} {w : Word α} {q l r x y z : Nat}
  {f : Line α} {a : Barrier} {R : Raw α g}

structure Split (g : RawScale) (n x y z : Nat) : Prop where
  eq : n=x+y+z*g.period
  left : 10*g.base ≤ x
  right : 10*g.base ≤ y
  shortL : x < (g.turns+2000)*g.base
  shortR : y < (g.turns+2000)*g.base

def spot (R : Raw α g) (a : Barrier) (f : Line α) (q x : Nat) :=
  R.first f q a.lo+x*q

structure Low (R : Raw α g) (w : Word α) (a : Barrier) (q : Nat)
    (f : Line α) (x y z : Nat) : Prop where
  support : R.Support w a.lo a.hi q f
  large : 200 ≤ R.top (R.count f q a.lo a.hi)
  ages : Split g (R.count f q a.lo a.hi) x y z

namespace Low
variable (s : R.Low w a q f x y z)
include s

theorem product :
    R.first f q a.lo+R.count f q a.lo a.hi*q =
      R.spot a f q (x+z*g.period)+y*q := by
  rw [s.ages.eq,show x+y+z*g.period=(x+z*g.period)+y by omega,Nat.add_mul,←Nat.add_assoc]
  rfl

theorem chain :
    a.lo+10*g.base ≤ R.spot a f q x ∧
    R.spot a f q x ≤ R.spot a f q (x+z*g.period) ∧
    R.spot a f q (x+z*g.period)+10*g.base ≤ a.hi := by
  have support := s.support
  have offset := support.offset
  have ages := s.ages
  have left := Nat.le_trans ages.left (Nat.le_mul_of_pos_right x support.positive)
  have right := Nat.le_trans ages.right (Nat.le_mul_of_pos_right y support.positive)
  have order := Nat.mul_le_mul_right q (Nat.le_add_right x (z*g.period))
  have last := (support.retained s.large).1
  rw [s.product] at last
  unfold spot at *
  omega

theorem fits : (Region.low a).Fits g (R.spot a f q x) (R.spot a f q (x+z*g.period)) := by
  obtain ⟨left,order,right⟩ := s.chain
  refine ⟨left,order,right,?_,?_⟩
  · have offset := s.support.offset
    have upper := Nat.mul_le_mul s.ages.shortL s.support.small
    unfold RawScale.exposure spot
    rw [Nat.succ_mul] at upper
    omega
  · have upper := Nat.mul_le_mul s.ages.shortR s.support.small
    have endCopies := (s.support.retained s.large).2
    rw [Nat.add_mul,Nat.one_mul,←Nat.add_assoc,s.product] at endCopies
    rw [Nat.succ_mul] at upper
    unfold RawScale.exposure
    omega

theorem pads : Iter R.pad (part w (R.spot a f q x) (R.spot a f q (x+z*g.period))) := by
  obtain ⟨left,order,right⟩ := s.chain
  have endBound := s.support.right
  rw [←cut_line R.letter w order (by omega),cut_sub s.support.letters (by omega) (by omega)]
  exact s.support.iter_pads x z

end Low

structure High (g : RawScale) (start origin c : Nat) : Prop where
  band : start+9*g.G ≤ origin ∧ origin ≤ start+11*g.G
  shift : c ≤ origin+4*g.base*g.d ∧ origin ≤ c+4*g.base*g.d

theorem High.fits {start origin c : Nat} (h : High g start origin c) :
    (Region.high start).Fits g c c := by
  have := h.band
  have := h.shift
  have room := g.room
  simp only [Nat.mul_assoc] at *
  change start+8*g.G≤c ∧ c=c ∧ c≤start+12*g.G
  omega

end Raw
end
end GSH.Mixed
