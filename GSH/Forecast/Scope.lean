module

public import GSH.Forecast.Inspect

@[expose] public section

set_option autoImplicit false
namespace GSH.Terminal
noncomputable section
open Classical Mixed Mixed.PacketSpec Setup Dispatch Necklaces CountClock Wiring
variable {A M V P R I J H E X Y : Type} {T : Avoider.Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {c : Nat}
variable {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {f g : High.Line A} {q v x y z Q d u r δ m ℓ : Int}

variable {C : Equipment S D Q} {π : Plan J H S.tag}
    {L : Orbit.Lamp A} {a₀ : Orbit.Factors L} {clock : Clock D a₀}
    {J₀ : Instructions D M V} {role : Physical.Role K.n}
    {veto : Int → Prop} {Δ : Int → Prop}
variable {h : H} {k b left α Z e num step : Int} {t : S.tag}

variable {C₀ : Equipment S D L.Q}
    {N : CountClock.Machine π I Y c} {j : Pitch π} {R₀ : Pilot.Registry S.tag num S.F.N}
    {C₁ : Harness C₀ π} {s t₀ : Screen} {aux : Y}
    {a₁ w₁ : N.Arm} {k₀ : Nat} {H₀ : Header D M V}

variable {name : Call p M V}
    {φ : Option (Necklaces.Name L.Q A × Stamp L.Q)} {o : Option (Stamp L.Q)}
    {C₂ : Field N j L num x z left ℓ r m}

variable {assign : S.tag → Int → Int → Y} {schedule : S.tag → Int → S.tag → Int}
    {w : Int}

open Mix Mix.Rounding
variable {y₀ p₀ j₀ c₀ v₀ ρ κ w₀ l₀ d₀ : Int}
    {t' : S.tag} {b₀ : Bool} {Y₀ : S.tag → Prop}

variable {h' : H} {i : S.tag} {pad drop tail : Int}

variable {Ys reach : Int}

variable {B : Type} {o₀ : Survey A} {u₀ : Option (Survey A)}

variable {k' v' δ' : Int}

namespace Circuit
variable (W : Circuit L C₀ N)
    {b' : Int} {i' : S.tag}

variable {src : Inlet C₁ N W.reg j g W.step x left c₀ t u e α h a₁}
    {vid : TPoint W.Ys → B} {α₀ α₁ : Out p M V} {val : M}

variable {r₁ d₁ x₁ v₁ y₁ u₁ : Int} {trace : Int → Int} {opt : Option S.tag}
   {o₁ : Survey A} {j₁ : S.tag}

structure Scope (o : Survey A) (x z r c₀ v e : Int)
    (opt : Option S.tag) : Prop where
  reading : o.represent N j (r-(x+z))
  whole : 2*(r-(x+z+W.reach))≥W.step
  near : 0≤W.reach ∧ W.reach≤π.d
  stage : 1000*W.Ys<W.step
  origin : Guards.Origin W.reg.book W.reg.m e opt
  digit : Digit S.F.N z
  rate : 0<v ∧ 1000*v<S.F.N
  start : c₀=x+v+e*W.step
  reaches : c₀≤r
  lift : 0≤e

theorem prox (inside : hitNear S o₀ z x₁) (rate : 0<v ∧ 1000*v<S.F.N) :
    nearby S (x₁+z-v) := by
  have := diameter inside.1 (centered S z)
  unfold nearby;omega

namespace Scope
variable {W} (scope : W.Scope (j:=j) o₀ x z r c₀ v e opt)
include scope

theorem nominal :
    -(2*π.d)≤x+z+W.reach+e*W.step-c₀ ∧
      x+z+W.reach+e*W.step-c₀≤2*π.d := by
  have := scope.near;have := scope.start;have := scope.digit.1;have := scope.digit.2
  have := scope.rate;have := W.high;omega

theorem room {b : Int} (small : b≤300*W.Ys) :
    2*(b+2*π.d)<W.step := by
  have := W.size;have := W.wide;have := scope.stage;omega

theorem present (showing : Ticket W.reg W.step W.reach ρ o₀.span t u δ)
    (small : ρ≤300*W.Ys) :
    ∃ k, Guards.Proposal W.reg.book W.reg.m k t u ∧
      r-(x+z+W.reach)=k*W.step+δ ∧ 0<k ∧ e≤k := by
  obtain ⟨_,low,high,k,p,eq⟩ := W.code scope.reading showing
  have l := scope.room small
  have positive := W.size
  refine ⟨k,p,by omega,?_,?_⟩
  · apply Classical.byContradiction;intro h
    have := Int.mul_le_mul_of_nonneg_right (show k≤0 by omega)
      (show 0≤W.step by omega)
    rw [Int.zero_mul] at this
    have := scope.whole;omega
  · apply Classical.byContradiction;intro h
    have := Int.mul_le_mul_of_nonneg_right (show k+1≤e by omega)
      (show 0≤W.step by omega)
    rw [Int.add_mul,Int.one_mul] at this
    have := scope.nominal;have := scope.reaches;omega

end Scope
end Circuit
end
end GSH.Terminal
