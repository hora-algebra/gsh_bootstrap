module

public import GSH.Beacon.Bank

@[expose] public section

/-!
Three-sum addresses at any fixed positive separation. Give each
label a separate coordinate, and use only the coordinate of the
first positive label when decoding.
-/
set_option autoImplicit false
namespace GSH.Beacon
open Mix Mix.Residues Mix.Addresses Mix.Carry
open scoped Classical
noncomputable section
variable {A : Type} {g m : Int}

structure Spread (A : Type) (g : Int) extends Book A where
  stride : gap=g
  big : g<order

theorem room (lo : g+1≤m) (hi : m≤3*(g+1)) {b : Int} (hb : 4*(g+1)<b)
    (h : Carry.Close b m 0 g) : False := by
  obtain ⟨i,l,r⟩ := h
  by_cases neg : i<0
  · have := Int.mul_le_mul_of_nonneg_right (show i≤-1 by omega) (show 0≤b by omega)
    rw [Int.neg_mul,Int.one_mul] at this
    omega
  · have := Int.mul_nonneg (show 0≤i by omega) (show 0≤b by omega)
    omega

def bit (g : Int) (i : Option A) (x : A) := if i=some x then g+1 else 0

theorem makeSpread (h : Listed A) (hg : 0≤g) : Generate (fun b : Spread A g => b.order) := by
  intro p hp
  obtain ⟨b⟩ := bank h.opt (large (4*(g+1))) hp
  let d := fun i => (b.pick i).val
  have step (i : A) := b.solve (fun x => bit g x i)
  let a : A → Int := fun i => (step i).choose
  have ok (i : Option A) (y : Option A) :
      Carry.Close (d i) (value a y) (if i=y then (if y=none then 0 else g+1) else 0) 0 := by
    cases y with
    | none => simp only [value,ite_true,ite_self]; exact Carry.Close.refl _ _
    | some x =>
      apply Carry.Close.of_eq_mod
      simp only [value,reduceCtorEq,ite_false]
      exact (step x).choose_spec i
  have ed : g<b.size := Int.lt_trans (by omega : g<4*(g+1))
    (lower (b:=b) none (b.pick none).property)
  refine ⟨⟨⟨a,b.size,g,hg,?_⟩,rfl,ed⟩,b.pos,b.cop⟩
  intro x u v i k l hits
  by_cases hi : some x=i
  · exact Or.inl hi
  by_cases hk : some x=k
  · exact Or.inr (Or.inl hk)
  by_cases hl : some x=l
  · exact Or.inr (Or.inr hl)
  have e := (((ok (some x) (some x)).add (ok (some x) u)).add (ok (some x) v)).symm
  have f := ((ok (some x) i).add (ok (some x) k)).add (ok (some x) l)
  simp only [hi,hk,hl,ite_true,ite_false,reduceCtorEq,Int.add_zero,value] at e f
  have out := (e.trans (hits.reduce (b.divisor (some x)))).trans f
  simp only [Int.add_zero,Int.zero_add] at out
  apply False.elim
  exact room (by split <;> split <;> omega) (by split <;> split <;> omega)
    (b.pick (some x)).property out

end
end GSH.Beacon
