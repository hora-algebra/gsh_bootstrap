module

public import GSH.Dispatch.Shifted

@[expose] public section

/-!
Preliminary choices through the microscopic tests. The
coarse channel, cutoff and guard policy come later.
-/
set_option autoImplicit false
namespace GSH.Setup
open Mixed Mixed.PacketSpec Dispatch Pinning Pilot Orbit Tuning
open scoped Classical
noncomputable section
variable {A M V X E J B C : Type} {T : Avoider.Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {P : Config E K.n K.τ}
open Mix.Residues

abbrev Bundle (K : Service T p) (J : Type) := PowerTrials.Alphabet K J

structure Before (K : Service T p) (D : Beacon.Ports U n)
    (J : Type) (h : Nat) where
  b : Int
  early : Dispatch.Early D b
  fresh : Coprime (2*K.τ) b
  m : Nat
  size : (m:Int)=D.order*b
  letters : Listed J
  Y : Base (Bundle K J) K.n h m
  marks : Mark A D.order b Y.Y.N
  coarse : D.E.Coarse marks.R
  pair : Tuning.Pair D.order b Y.Y.N coarse.order 1
  clean : Coprime (2*K.τ) coarse.order
  d : Nat
  width : Tuning.Width D.order b coarse.order 1 Y.Y.N d

namespace Before
variable {h : Nat} (R : Before K D J h)

def stride := R.Y.Y.stride R.d
theorem positive : 0<R.stride := R.Y.Y.size R.width.pos

theorem bp : 0<R.b := by
  have := R.early.stride
  have := D.pos
  omega

theorem factor : D.order∣(R.m:Int) := by rw [R.size]; exact Int.dvd_mul_right ..

abbrev cutoff := R.marks.R+12*R.b+10^6*(R.stride+R.marks.R+100*R.m+1)

theorem gap : R.marks.R+12*R.b≤R.cutoff ∧ 1000000*R.stride<R.cutoff := by
  have := R.marks.reading
  have := R.Y.Y.np
  have := R.bp
  have := R.positive
  unfold cutoff
  omega

abbrev lamp : Lamp A := R.marks.lamp R.early R.cutoff R.gap.1
abbrev factors := R.marks.factors R.early R.cutoff R.gap.1 R.pair
def clock : Clock D R.factors := ⟨R.coarse,rfl,rfl,rfl⟩

theorem large : 0<R.cutoff := Int.lt_of_lt_of_le R.lamp.kp
    (by have := R.lamp.look; have := R.lamp.bp;change R.lamp.k≤R.lamp.Q;omega)

theorem separated (hp : Coprime (2*K.τ) D.order) : Coprime (2*K.τ) R.factors.total := by
  change Coprime (2*K.τ) (D.order*(R.coarse.order*1)*R.b)
  rw [Int.mul_one]
  exact (hp.product R.clean).product R.fresh

theorem before (K : Service T p) (D : Beacon.Ports U n)
    (hj : Listed J) (h : Nat) (b₀ y₀ d₀ : Int) :
    ∃ R : Before K D J h, b₀<R.b ∧ y₀<R.lamp.B ∧ d₀<R.stride := by
  have p₀ : 0<2*K.τ := Int.mul_pos (by decide) (Mix.Phases.prod_pos _)
  obtain ⟨b,B,pb,ab⟩ := larger (Int.mul_pos D.pos p₀) (max b₀ (10000*D.order+1))
  have early : Dispatch.Early D b :=
    ⟨D.pos,by unfold Beacon.Ports.order;rw [Int.mul_one],
      by rw [Int.mul_one];exact D.separate,
      unitRight _,by omega,(ab.symm.part (Int.dvd_mul_right ..)).symm⟩
  have pm := Int.mul_pos D.pos pb
  obtain ⟨Y⟩ := base (PowerTrials.listed K hj) K.n h (D.order*b).toNat (by omega)
  obtain ⟨j,L⟩ := Tuning.mark (A:=A) ⟨_,K.enum⟩ D.order b Y.Y.N (max y₀ (100000*(D.order*b)+10*Y.Y.N))
  obtain ⟨Z,crt,z⟩ := Dispatch.coarse early j Y.Y.np p₀
  obtain ⟨d,fine,w⟩ := Tuning.stride crt Y.Y.np d₀
  exact ⟨⟨b,early,(ab.symm.part (Int.dvd_mul_left ..)).symm,_,Int.toNat_of_nonneg (by omega),
    hj,Y,j,Z,crt,z,d,w⟩,show b₀<b by omega,show y₀<j.B by omega,fine⟩

end Before
end
end GSH.Setup
