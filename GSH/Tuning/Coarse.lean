module

public import GSH.Tuning.Foundation

@[expose] public section

/-!
The two coarse moduli can be chosen above all the thresholds
used at the preassigned exact and fine orders. The extra factor
U can include every order used externally.
-/
set_option autoImplicit false
namespace GSH.Tuning
open Orbit Pilot Pinning Mix.Residues
variable {A E : Type} {n k K m : Nat} {τ u v w M b F P : Int}

variable {U y : Int}

structure Pair (M b y F P : Int) : Prop where
  fp : 0<F
  pp : 0<P
  together : Coprime F P
  small : Coprime M (F*P)
  stride : Coprime (F*P) b
  fine : Coprime y (F*P)

theorem pair (a : Early u v w M b) (yp : 0<y) (up : 0<U) (lo : Int) :
    ∃ F P, lo<F ∧ lo<P ∧ Pair M b y F P ∧ Coprime U (F*P) := by
  have p := Int.mul_pos a.pos (show 0<b by have := a.stride;have := a.pos;omega)
  have h := Int.mul_pos (Int.mul_pos p yp) up
  obtain ⟨F,e,f,j⟩ := larger h lo
  obtain ⟨P,b,t,w⟩ := larger (Int.mul_pos h f) lo
  have d := (j.product ((w.symm.part (Int.dvd_mul_right ..)).symm)).symm
  have v := d.part (Int.dvd_mul_right ..)
  have r := v.part (Int.dvd_mul_right ..)
  exact ⟨F,P,e,b,⟨f,t,(w.symm.part (Int.dvd_mul_left ..)).symm,
    (r.part (Int.dvd_mul_right ..)).symm,r.part (Int.dvd_mul_left ..),
    (v.part (Int.dvd_mul_left ..)).symm⟩,(d.part (Int.dvd_mul_left ..)).symm⟩

def Mark.lamp (j : Mark A M b y) (a : Early u v w M b)
    (Q : Int) (big : j.R+12*b≤Q) : Lamp A where
  m := M
  b := b
  B := j.B
  k := j.R
  Q := Q
  n := j.N
  marks := j.marks
  pos := a.pos
  stride := a.stride
  gap := j.gap
  radius := j.radius
  bound := by have := a.stride;have := a.pos;have := j.domination;omega
  look := big

def Mark.factors (j : Mark A M b y) (a : Early u v w M b)
    (Q : Int) (big : j.R+12*b≤Q) (c : Pair M b y F P) :
    Factors (j.lamp a Q big) where
  u := u
  v := v
  w := w
  F := F
  P := P
  product := a.product
  c₁ := a.first
  c₂ := a.second
  f₀ := c.fp
  p₀ := c.pp
  c₃ := c.small
  c₄ := c.together
  c₅ := (a.apart.symm.product c.stride.symm).symm

end GSH.Tuning
