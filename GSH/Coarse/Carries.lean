module

public import GSH.Ordinary.Order
public import GSH.Multiple.Dispatch

@[expose] public section

/-!
Uniform carry estimates for signed variable left contributions.
At any block of weight q the two guard decompositions cost less
than twice q, independently of their own lower order.
-/
set_option autoImplicit false
namespace GSH.Coarse
open Ordinary Pack Stages

variable {q w N L u v v' z z' a a' b ε r : Int}

theorem carry (p : 0<q) (l : -(r*q)≤ε) (u : ε≤r*q)
    (z a a' : Int) :
    -(r+2)≤(z%q+a%q-a'%q+ε)/q ∧ (z%q+a%q-a'%q+ε)/q≤r+2 := by
  obtain ⟨z₁,z₂⟩ := rem p z
  obtain ⟨a₁,a₂⟩ := rem p a
  obtain ⟨v₁,v₂⟩ := rem p a'
  rw [Int.le_ediv_iff_mul_le p,Int.ediv_le_iff_le_mul p]
  simp only [Int.neg_mul,Int.add_mul]
  omega

theorem cross_block {u' : Int} (p : 0<q) (pw : 0<w)
    (div : q*w ∣ N) (c : Enc q w a u) (c' : Enc q w a' u')
    (h : (a'+b)/q%w=u'+v) (l : -(r*q)≤ε) (e : ε≤r*q)
    (target : z=(a+b+ε)%N) : Close w (r+2) (u+v) (z/q) := by
  let src := a'+b
  let low := src%q + a%q - a'%q + ε
  let high := src/q + a/q - a'/q
  have ps := Int.emod_add_mul_ediv src q
  have pa := Int.emod_add_mul_ediv a q
  have pb := Int.emod_add_mul_ediv a' q
  have eq : a+b+ε=low+q*high := by
    unfold low high
    rw [Int.mul_sub,Int.mul_add]
    unfold src at *
    omega
  have near : z%(q*w)=(a+b+ε)%(q*w) := by
    rw [target,Int.emod_emod_of_dvd _ div]
  have mono := (split p near).2
  rw [eq,Int.add_mul_ediv_left _ _ (Int.ne_of_gt p)] at mono
  obtain ⟨t,tt⟩ := emod_decomp pw c
  obtain ⟨m,mm⟩ := emod_decomp pw c'
  have top : high=u+v+w*((src/q)/w+t-m) := by
    have s := Int.emod_add_mul_ediv (src/q) w
    change src/q%w=u'+v at h
    unfold high
    rw [Int.mul_sub,Int.mul_add]
    omega
  have bound := carry p l e src a a'
  refine ⟨low/q,bound.1,bound.2,?_⟩
  rw [mono,top,←Int.add_assoc,Int.add_mul_emod_self_left,Int.add_comm]


end GSH.Coarse
