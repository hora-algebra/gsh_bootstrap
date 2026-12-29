module

public import GSH.Bidding.Reach

@[expose] public section

/-! A pending suffix is enough to recover the reverse
inequality from cost to visit count. If it starts in the
middle of the word, the earlier boundary itself is expensive. -/
set_option autoImplicit false
namespace GSH.Bidding
open Mixed Mixed.Cold Mixed.Geom Geom.Tape Mixed.PacketSpec Incidence Beacon
open Avoider Recall Mix.Residues
open scoped Classical
noncomputable section
variable {A M V H Y E Aux : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {U : Tables p} {n b d L : Nat} {D : Ports U n}
    {w v : Journal A M (Record D M V b Aux) g.d} {i j h r q z k : Nat}
    {a c : PortRef A M V D b Aux g.d}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {δ x y u v₀ x' y' : Int}
variable {t : Incidence.Program A M V D b Aux g.d} {l m : PortRef A M V D b Aux g.d}
variable {P Q : Line} {n₀ m₀ : Nat}

theorem scale (h : Nat) : reach h+2000≤spread h ∧
    short h+2000≤spread h ∧ 2*(spread h+2000)+1≤horizon h := by
  have v := Nat.mul_le_mul_left (h+10) (show 1≤h+10 by omega)
  rw [Nat.mul_one] at v
  unfold reach Opportunity.width Opportunity.radius short spread horizon Opportunity.m0
  omega

structure Unpaid (F : Almanac T R s C L (Record D M V b Aux))
    (w : Journal A M (Record D M V b Aux) g.d) (r i z : Nat) : Prop where
  valid : Almanac.permitted L w
  pending : Pending w r
  free : r=0 ∨ block (F.changed w) r+z≤block (F.changed w) i

namespace Unpaid
variable (v₁ : Unpaid F w r i z)
include v₁

theorem far {x y : Nat} (early : r≤x)
    (lt : block (F.changed w) x+k<block (F.changed w) y) :
    pay F w x+5*(k*s.δ)≤pay F w y := by
  rw [←pay_eq,←pay_eq]
  exact v₁.pending.spend F v₁.valid early lt

theorem untouched {x : Nat} (length : k<z)
    (near : pay F w i≤pay F w x+k*s.δ) : r≤x := by
  rcases v₁.free with zero|late
  · omega
  apply Nat.le_of_not_gt
  intro lo
  have spent := v₁.far (Nat.le_refl r)
    (show block (F.changed w) r+k<block (F.changed w) i by omega)
  have e : pay F w x≤pay F w r := (F.line _).ordered _ (Nat.le_of_lt lo)
  by_cases pos : k=0
  · have a := (blocks_later (show block (F.changed w) r<block (F.changed w) i by omega)).2
    have f := a.alive
    have b := (blocks_later (show block (F.changed w) r<block (F.changed w) i by omega)).1
    have t := nextBlock (show block (F.changed w) r<block (F.changed w) i by omega)
    have c := (F.changed w).slope s.δ f.1 f.2
      (show x+1≤_ from Nat.le_trans lo (Nat.le_of_lt t))
      (by have := s.large;have := s.gap;have := s.enough;omega)
    have y := (F.changed w).ordered s.δ b
    rw [pay_eq,pay_eq] at c y
    rw [pos,Nat.zero_mul] at near
    omega
  have := Nat.mul_pos (Nat.pos_of_ne_zero pos) (F.measured _ v₁.valid).pos
  omega

theorem covers {x y : Nat} (length : k<z)
    (a : distance (pay F w i) (pay F w x) (k*s.δ))
    (b : distance (pay F w i) (pay F w y) (k*s.δ)) :
    block (F.changed w) y≤block (F.changed w) x+z := by
  apply Nat.le_of_not_gt
  intro lt
  have before := v₁.untouched length a.1
  have := v₁.far before lt
  have pos := Nat.mul_lt_mul_of_pos_right length (F.measured _ v₁.valid).pos
  unfold distance at *
  omega

theorem weak (eq : z=horizon h)
    (x : a.Known L (Journal.erase w)) (y : c.Known L (Journal.erase w))
    (ax : distance (pay F w i) (bill F (Journal.erase w) a.output) ((spread h+2000)*s.δ))
    (ay : distance (pay F w i) (bill F (Journal.erase w) c.output) ((spread h+2000)*s.δ)) :
    block (F.changed w) c.output≤block (F.changed w) a.output+z := by
  rw [←x.label (F:=F) v₁.valid,←y.label (F:=F) v₁.valid]
  exact v₁.covers (k:=spread h+2000) (by have := scale h;omega) ax ay

end Unpaid

end
end GSH.Bidding
