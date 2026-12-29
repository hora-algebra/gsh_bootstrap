module

public import GSH.Pilot.Positive

@[expose] public section

/-!
Ordering of the parameters. The microscopic order can be
chosen arbitrarily late, subject to the one factorization of
the exact tests fixed before the angular scale.
-/
set_option autoImplicit false
namespace GSH.Tuning
open Orbit Pilot Pinning Mix.Residues
variable {A E : Type} {n k K m : Nat} {τ u v w M b F P : Int}


structure Early (u v w M b : Int) : Prop where
  pos : 0<M
  product : M=u*(v*w)
  first : Coprime u (v*w)
  second : Coprime v w
  stride : M+1<b
  apart : Coprime M b

theorem early (pos : 0<M) (e : M=u*(v*w)) (l : Coprime u (v*w)) (r : Coprime v w)
    (limit : Int) : ∃ b, limit<b ∧ Early u v w M b := by
  obtain ⟨b,bg,_,h⟩ := larger pos (max limit (M+1))
  exact ⟨b,by omega,pos,e,l,r,by omega,h⟩

structure Mark (A : Type) (M b y : Int) where
  B : Int
  N : Nat
  marks : Mix.Keys.Ranks A B N
  R : Int
  narrow : y+3*b+2≤B
  gap : 12*b<B
  token : 1000*(M*b)+3*b+2≤B
  radius : 61*B≤R
  domination : N*B+100*B≤R
  reading : y≤R

theorem mark (ha : Listed A) (M b y lo : Int) :
    ∃ j : Mark A M b y, lo<j.B := by
  obtain ⟨l,all⟩ := ha
  let B := max (max (lo+1) (y+3*b+2)) (max (12*b+1) (1000*(M*b)+3*b+2))
  obtain ⟨r⟩ := Mix.Keys.ranks (n:=l.length) (A:=A)
    ⟨l,Nat.le_refl _,fun x _ => all _⟩ B
  let N := l.length^(20*B).toNat
  let R := max (max (61*B) y) (N*B+100*B)
  have t : (N:Int)*B+100*B≤R := Int.le_max_right ..
  have h : max (61*B) y≤R := Int.le_max_left ..
  refine ⟨⟨B,N,r,R,?_,?_,?_,by omega,t,by omega⟩,?_⟩ <;> dsimp [B] <;> omega

end GSH.Tuning
