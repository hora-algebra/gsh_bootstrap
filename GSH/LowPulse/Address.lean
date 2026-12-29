module

public import GSH.LowPulse.Meta
public import GSH.Mix.Powers
public import GSH.Mix.Keys

@[expose] public section

/-!
One separated address is assigned to every concrete low
tag. Only informed tags actually transmit it. The zero word
represents all other tags. Addresses also serve as the least
digit for the point tests, so it is important to reserve 0.
-/
set_option autoImplicit false
namespace GSH.LowPulse
open Mix.Addresses
variable {I : Type} {x y z δ m : Int}

structure Address (I : Type) where
  book : Book I
  room : 1000000≤book.order
  space : 10000≤book.gap
  bound : ∀ t, Digit book.order (book.addr t)

theorem address (h : Listed I) : Nonempty (Address I) := by
  obtain ⟨l,e⟩ := h
  obtain ⟨f,k,i⟩ := Mix.Keys.numbering l
  have a : ∀ i, f i≤l.length := fun t => Nat.le_of_lt (k t (e t))
  let n : Int := 10^l.length
  have p : 0<n := Int.pow_pos (by decide)
  let g := 10*(1000000*n)
  let b := powers f (fun u v => i u v (e u) (e v)) a
    (by decide : (0:Int)≤10000) (by decide : (10000:Int)<1000000)
    (show 10*(1000000*10^l.length)≤g from Int.le_refl _)
  refine ⟨b,show 1000000≤g by unfold g;omega,Int.le_refl _,?_⟩
  intro t
  have u : 0≤code f t ∧ code f t≤n := code_bound a (some t)
  change 0≤1000000*code f t ∧ 1000000*code f t<g
  unfold g
  omega

theorem metric (p : Close m δ x y) : Mix.Carry.Close m x y δ := by
  obtain ⟨e,l,h,eq⟩ := p
  obtain ⟨k,lo,hi⟩ := Mix.Carry.Close.of_eq_mod eq
  exact ⟨k,by omega,by omega⟩

theorem tolerance (p : Mix.Carry.Close m x y δ) : Close m δ x y := by
  obtain ⟨e,l,h⟩ := p
  refine ⟨y-(x+e*m),by omega,by omega,?_⟩
  rw [show x+(y-(x+e*m))=y-e*m by omega,Int.sub_mul_emod_self_right]

namespace Address
variable (a : Address I)

abbrev B := a.book.order
abbrev val := a.book.atOpt
theorem pos : 0<a.B := by change 0<a.book.order;have := a.room;omega
theorem safe (t : Option I) : Digit a.B (a.val t) := by
  cases t with
  | none => exact ⟨Int.le_refl _,a.pos⟩
  | some t => exact a.bound t

def clear (u : Int) := ∀ t, ¬Close a.B 200 u (a.val t)

def banned (t : I) (β : Int) := a.book.lowVeto 1000 t β

theorem cost (z : Int) : Mix.Small (fun t => a.banned t (z-a.book.addr t)) 2 :=
  (a.book.low_cost (r:=1000) z (by have := a.space;omega)).implies
    fun _ h => ⟨_,by omega,h⟩

theorem clear_off {i j : I} (d : i≠j) (b : ¬a.banned j y)
    (near : Close a.B 10 (a.book.addr i+y) z) : a.clear z := by
  intro k close
  exact b ⟨i,k,d,(metric (near.trans close)).mono (by decide)⟩

theorem far (p : a.clear (x%m)) (e : a.B=m) :
    200<x%m ∧ x%m<m-200 := by
  subst m
  have h := p none
  change ¬Close a.B 200 (x%a.B) 0 at h
  have l := Int.emod_nonneg x (Int.ne_of_gt a.pos)
  have u := Int.emod_lt_of_pos x a.pos
  constructor
  · apply Int.lt_of_not_ge
    intro d
    exact h ⟨-(x%a.B),by omega,by omega,by congr 1; omega⟩
  · apply Int.lt_of_not_ge
    intro d
    exact h ⟨a.B-x%a.B,by omega,by omega,by rw [show x%a.B+(a.B-x%a.B)=a.B by omega,
        Int.emod_self,Int.zero_emod]⟩

end Address
end GSH.LowPulse

