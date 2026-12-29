module

public import GSH.Mix.Signal

@[expose] public section

/-!
The two coarse lists of §7.6. Common-coordinate separation and the
ordered bits of Chapter 2 are explicit premises. The covering bounds,
inclusion, and passage from signed angular sums to actual lists are proved.
-/

set_option autoImplicit false
namespace GSH.Mix.Fine
open GSH.Mix.Carry

variable {co : Clock} {k : Nat} {F P : Type}
  {x y z : Word} {δ r t d : Int}

def commonSum (slots : List Nat) (x : Word) : Int := (slots.map x).sum

theorem commonMoves {B : Int} {slots : List Nat}
    (move : ∀ i, i ∈ slots → Close B (y i) (x i) d) :
    Close B (commonSum slots y) (commonSum slots x) (slots.length*d) := by
  induction slots with
  | nil =>
    simp [commonSum]
    exact Close.refl _ _
  | cons i is ih =>
    have now := move i (by simp)
    have prev := ih (fun j hj => move j (by simp [hj]))
    simpa [commonSum,Int.add_mul,Int.add_comm] using now.add prev

theorem commonAdd (slots : List Nat) (x y : Word) :
    commonSum slots (fun i => x i+y i) = commonSum slots x + commonSum slots y := by
  induction slots with
  | nil => simp [commonSum]
  | cons i is ih =>
    simp only [commonSum,List.map_cons,List.sum_cons] at ih ⊢
    omega

structure BitBlock (c : Clock) (m : Nat) (δ : Int) (F : Type) where
  layer : Layer c m F
  sel : F → Prop
  apart : layer.separated sel δ

structure Scan (c : Clock) (m : Nat) (δ : Int) (F P : Type) where
  modules : List (BitBlock c m δ F)
  fields : F → P
  rfields : F → P
  slots : List Nat
  inside : ∀ i, i ∈ slots → i < m
  common : Int
  base : ∀ i, i ∈ slots → c.b i = common
  edge : F → F → Int → Prop
  sep : ∀ u v a b r s, u ≠ v → a ≠ b → edge u v r → edge a b s →
       Close common r s (slots.length*δ + slots.length*δ) → u=a ∧ v=b

namespace Scan
variable (q : Scan co k δ F P) {u v : F}

def cross (x : Word) (d : Int) (w : F × F) : Prop :=
  w.1 ≠ w.2 ∧ ∃ a, q.edge w.1 w.2 a ∧
     Close q.common (commonSum q.slots x) a (q.slots.length*d)

def own (x : Word) (d : Int) (w : F × F) : Prop :=
  w.1=w.2 ∧ ∃ b, b ∈ q.modules ∧ b.sel w.1 ∧ b.layer.indicated x w.1 d

def marked (x : Word) (d : Int) (w : F × F) : Prop :=
  q.cross x d w ∨ q.own x d w

def project (w : F × F) : P × P := (q.fields w.1,q.rfields w.2)

def claims (x : Word) (d : Int) (w : P × P) : Prop :=
  ∃ ab, q.marked x d ab ∧ q.project ab=w

def budget := 1 + q.modules.length*4

theorem crossFew (x : Word) :
    Small (q.cross x δ) 1 := by
  apply Small.unique
  rintro ⟨u,v⟩ ⟨a,b⟩ ⟨uv,r,ur,r0⟩ ⟨ab,s,us,s0⟩
  obtain ⟨eq,eq'⟩ := q.sep u v a b r s uv ab ur us (r0.symm.trans s0)
  rw [eq,eq']

theorem ownFew (x : Word) :
    Small (q.own x δ) (q.modules.length*4) := by
  have few := Small.overList (r := fun b l => b.sel l ∧ b.layer.indicated x l δ)
    q.modules (fun b _ => b.layer.few b.apart x)
  apply (few.image (fun l => (l,l))).implies
  rintro ⟨u,v⟩ ⟨eq,b,hb,sel,mark⟩
  exact ⟨u,⟨b,hb,sel,mark⟩,Prod.ext rfl eq⟩

theorem claimsFew (x : Word) : Small (q.claims x δ) q.budget :=
  ((q.crossFew x).or (q.ownFew x)).image q.project

theorem moves {w : F × F} (seen : q.marked x r w)
    (step : ∀ i, i < k → Close (co.b i) (y i) (x i) d)
    (budget : d+r ≤ t) : q.marked y t w := by
  rcases seen with ⟨uv,a,edge,dist⟩ | ⟨eq,b,hb,sel,hit⟩
  · have move : ∀ i, i ∈ q.slots → Close q.common (y i) (x i) d := by
      intro i hi
      rw [←q.base i hi]
      exact step i (q.inside i hi)
    have joint := (commonMoves move).trans dist
    refine Or.inl ⟨uv,a,edge,joint.mono ?_⟩
    rw [←Int.mul_add]
    exact Int.mul_le_mul_of_nonneg_left budget (by omega)
  · refine Or.inr ⟨eq,b,hb,sel,b.layer.move hit ?_ budget⟩
    exact fun i hi => step i (b.layer.inside i hi)

theorem propagate {w : P × P} (seen : q.claims x r w)
    (step : ∀ i, i < k → Close (co.b i) (y i) (x i) d)
    (budget : d+r ≤ t) : q.claims y t w := by
  obtain ⟨uv,cert,eq⟩ := seen
  exact ⟨uv,q.moves cert step budget,eq⟩

/-- The alternatives available on any unequal pair of concrete tags:
different full labels supply the common-coordinate witness. Equal labels
on different tags supply the ordered bit count in their shared module. -/
def witness (u v : F) (x y : Word) : Prop :=
  (u ≠ v ∧ q.edge u v (commonSum q.slots x + commonSum q.slots y)) ∨
  (u = v ∧ ∃ b, b ∈ q.modules ∧ b.sel u ∧ b.layer.ordered x y u)

theorem fromWitness (h : q.witness u v x y) :
    q.claims (fun i => x i+y i) 0 (q.fields u,q.rfields v) := by
  refine ⟨(u,v),?_,rfl⟩
  rcases h with ⟨neq,edge⟩ | ⟨eq,b,hb,sel,ord⟩
  · refine Or.inl ⟨neq,_,edge,?_⟩
    rw [commonAdd,Int.mul_zero]
    exact Close.refl _ _
  · refine Or.inr ⟨eq,b,hb,sel,b.layer.fire (d := 0) ord ?_ (Int.le_refl _)⟩
    exact fun _ _ => Close.refl _ _


structure Space (co : Clock) (k : Nat) (δ r : Int) : Prop where
  room : r+7*co.lost k < co.b 0
  wide : 100*(co.lost k+r+10) ≤ δ

/-- The threshold used to detect an actual coarse mismatch. -/
theorem narrow (left : Signed co x k) (right : Signed co y k)
    (target : Canonical co z k)
    (cl : Close (co.w k) (val co z k) (val co x k + val co y k) r)
    (width : Space co k δ r) (h : q.witness u v x y) :
    q.claims z (δ/3) (q.fields u,q.rfields v) := by
  have small := h
  apply q.propagate (d := r+7*co.lost k+7) (q.fromWitness small)
  · exact fun _ im => coarse_pair left right target cl width.room im
  · have := co.lostNonneg k
    have := cl.radius
    have := width.wide
    omega

/-- This inclusion goes from the genuine total to the nominal one,
which is vital when fine tags disagree on a coarse agreement. -/
theorem inclusion (actual : Canonical co x k) (nominal : Canonical co y k)
    (cl : Close (co.w k) (val co x k) (val co y k) r)
    (width : Space co k δ r)
    (w : P × P) (h : q.claims x (δ/3) w) : q.claims y δ w := by
  apply q.propagate (d := r+7*co.lost k+7) h
  · exact fun _ im => coarse_digit actual nominal cl.symm width.room im
  · have := co.lostNonneg k
    have := cl.radius
    have := width.wide
    omega

theorem narrowFew (x : Word) (d0 : 0 ≤ δ) : Small (q.claims x (δ/3)) q.budget := by
  apply (q.claimsFew x).implies
  exact fun _ h => q.propagate (d := 0) h (fun _ _ => Close.refl _ _) (by omega)

end Scan
end GSH.Mix.Fine

