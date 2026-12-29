module

public import GSH.Dispatch.Instructions
public import GSH.Tuning.Sound

@[expose] public section

/-!
Specialize the three exact and two coarse channels. Only the
forward marker channel is needed in addition to the ordinary
absolute congruences. The two unused moduli can be one.
-/
set_option autoImplicit false
namespace GSH.Dispatch
open Mixed.PacketSpec Beacon Orbit Tuning Mix.Residues
open scoped Classical
noncomputable section
variable {A M V : Type} {p : Param} {U : Tables p} {n : Nat} {D : Ports U n}
    {L : Lamp A} {a : Factors L} {f g : High.Line A} {d b c z t j k ε q l r δ : Int}

theorem unitRight (x : Int) : Coprime x 1 := ⟨0,1,by simp⟩

abbrev Early (D : Ports U n) (b : Int) :=
  Tuning.Early D.plain D.micro 1 D.order b

theorem early (D : Ports U n) (lo : Int) : ∃ b, lo<b ∧ Early D b :=
  Tuning.early D.pos (by unfold Ports.order;rw [Int.mul_one])
    (by rw [Int.mul_one];exact D.separate) (unitRight _) _

theorem coarse (h : Early D b) {y u : Int} (j : Mark A D.order b y)
    (hi : 0<y) (up : 0<u) :
    ∃ Z : D.E.Coarse j.R, Tuning.Pair D.order b y Z.order 1 ∧ Coprime u Z.order := by
  have base : 0<b := by have := h.pos; have := h.stride;omega
  have jp : 0≤j.R := by have := j.reading; omega
  have hp := Int.mul_pos (Int.mul_pos (Int.mul_pos D.pos base) hi) up
  obtain ⟨Z⟩ := D.E.after j.R jp _ hp
  have a := Z.cop.symm.part (Int.dvd_mul_right ..)
  have g := a.part (Int.dvd_mul_right ..)
  refine ⟨Z.code,?_,(Z.cop.symm.part (Int.dvd_mul_left ..)).symm⟩
  refine ⟨Z.pos,by decide,unitRight _,?_,?_,?_⟩
  · rw [Int.mul_one]; exact (g.part (Int.dvd_mul_right ..)).symm
  · rw [Int.mul_one]; exact g.part (Int.dvd_mul_left ..)
  · rw [Int.mul_one]; exact (a.part (Int.dvd_mul_left ..)).symm

structure Clock (D : Ports U n) {L : Lamp A} (a : Factors L) where
  coarse : D.E.Coarse L.k
  absolute : a.u=D.plain
  forward : a.v=D.micro
  rough : a.F=coarse.order

theorem clock {y Q : Int} (j : Mark A D.order b y)
    (h : Early D b) (s : j.R+12*b≤Q) (Z : D.E.Coarse j.R)
    (c : Tuning.Pair D.order b y Z.order 1) :
    Nonempty (Clock D (j.factors h Q s c)) :=
  ⟨Z,rfl,rfl,rfl⟩

end
end GSH.Dispatch
