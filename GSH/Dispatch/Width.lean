module

public import GSH.Dispatch.Transport

@[expose] public section

/-!
Width requirements for all lifted phases at once.
For unshifted phases the margins follow just from the two
outer cut bounds and the layer lengths.
-/
set_option autoImplicit false
namespace GSH.Dispatch
open Mixed Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {A M V H : Type} {T : Avoider.Action A M V} {p : Param}
  {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
open Pulse High Scan Pinning PowerTrials
variable {E : Type} {K : Service T p} {P : Config E K.n K.τ}
  {a z x y r ρ δ m : Int} {f h : High.Line A}
namespace Station
variable (S : Station K P) (c : Calls p M V H K.n)
  {i : In p V} {o : Out p M V} {t t' : S.tag} {point : Option H}
variable {L : Orbit.Lamp A} {a₀ : Orbit.Factors L} {C : Clock D a₀}
  {J : Instructions D M V} {j : P.J} {family : Family K.n}
  {veto display : Int → Prop} {W : Assembly.Protection S.B veto display}
  {d b u l q κ o : Int} {g : High.Line A} {a₁ : P.B}
  {point₀ : PowerTrials.Point S.B z}
  {draft : S.B.Draft z (.ordinary family) j a₁ u}
  {plan : S.selected c j (shift f x) z family}
open Pilot
variable {role : Physical.Role K.n} {Q : S.tag → Int → Int → Prop}
    {mode : Mode S.B role m} {α v w y' iso : Int}
    {extraDraft : S.B.Draft z role j a₁ o}
    {batch : Pilot.Launch (S.X.atKey j) extraDraft a₀ f m q d x l r v α}
    {s : Fin n} {idx : Fin P.copies}

theorem representative (pos : 0<q)
    (span : max ((S.F.lev K.n).M) (l-x)+3*(K.τ*q)≤r-x) (v : Int) :
    S.rep q x l r v := by
  have H := Int.mul_pos pos P.tp
  obtain ⟨w,a,b,e⟩ := Mix.Residues.in_band H
    (x+max ((S.F.lev K.n).M) (l-x)+K.τ*q) v
  rw [Int.mul_comm q K.τ] at b
  exact ⟨w-x,by rw [show x+(w-x)=w by omega];exact e,by omega,
    by unfold Warm;omega⟩

def width := (S.F.lev K.n).M+S.F.a

structure Outer (L : Orbit.Lamp A) (q d x l r : Int) : Prop where
  pos : 0<q
  small : q≤d
  allowance : K.τ*q≤S.width
  look : L.k+12*L.b≤S.width
  onset : l≤x+1000*S.width
  far : x+31*S.F.N+3*d+L.k≤r

theorem width_bounds :
    0≤(S.F.lev K.n).M ∧ 0<S.width ∧ 1000*S.width≤S.F.N := by
  have := S.F.large
  have := S.F.ap
  rcases S.F.general (Nat.le_refl K.n) with ⟨_,_,_,_,_,_⟩
  unfold width
  omega

namespace Outer
variable {S} (o₀ : S.Outer L q d x l r)
include o₀

theorem reps (v : Int) : S.rep q x l r v := by
  apply S.representative o₀.pos
  have := S.width_bounds
  have := S.F.ap
  obtain ⟨_,_,_,_,_,_⟩ := o₀
  have := L.kp
  unfold width at *
  omega

theorem fits {y : Int} (large : 10000*S.width<y) (small : 1000*y<S.F.N) :
    travel S.B L q d x l r y := by
  have := S.width_bounds
  have := S.F.ap
  have := L.kp
  have := L.bp
  have qτ := Int.mul_le_mul_of_nonneg_right (show 1≤K.τ by have := P.tp;omega)
    (Int.le_of_lt o₀.pos)
  rw [Int.one_mul] at qτ
  obtain ⟨_,_,_,_,_,_⟩ := o₀
  unfold width at *
  unfold travel
  simp only [F] at *
  exact ⟨⟨by omega,⟨by omega,by omega⟩,by omega,by omega,by omega⟩,by omega,by omega⟩

end Outer

end Station
end
end GSH.Dispatch
