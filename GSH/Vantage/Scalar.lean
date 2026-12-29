module

public import GSH.Forecast.Arbitrate
public import GSH.Mix.GridAngle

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

open Mix.Tiles
variable {screen : Grid} {period span : Int} {z₁ z₂ b₁ b₂ a₂ b₃ δ₁ η : Int}

open Carry

theorem moves (grid : Valid period span screen) (p : 0<d)
    (near : x+period<y+span ∧ y+period<x+span) :
    Carry.Close period (distance d period screen x-distance d period screen y) (y-x) (2*d) := by
  obtain ⟨k,ε,h,l,u⟩ := grid.drift near
  have a := mode_bit period screen x
  have b := mode_bit period screen y
  have upper := Int.mul_le_mul_of_nonneg_right
    (show mode period screen x-mode period screen y≤1 by unfold Angular.Bit at *;omega)
    (Int.le_of_lt p)
  have lower := Int.mul_le_mul_of_nonneg_right
    (show -1≤mode period screen x-mode period screen y by unfold Angular.Bit at *;omega)
    (Int.le_of_lt p)
  rw [Int.sub_mul,Int.one_mul] at upper
  rw [Int.neg_mul,Int.sub_mul,Int.one_mul] at lower
  refine ⟨-k,?_⟩
  rw [Int.neg_mul];unfold distance top;omega

theorem locked (grid : Valid period span screen) (p : 0<d)
    (wide : 2*period≤span) (mid : 25*(x-y)<period ∧ 25*(y-x)<period)
    (equal : distance d period screen x/d=distance d period screen y/d) :
    x-y<10*d := by
  obtain ⟨k,l,u⟩ := moves grid p (x:=x) (y:=y) (by omega)
  have close : -d<distance d period screen x-distance d period screen y ∧
      distance d period screen x-distance d period screen y<d := by
    have a := Int.emod_add_mul_ediv (distance d period screen x) d
    rw [equal] at a
    have b := Int.emod_add_mul_ediv (distance d period screen y) d
    have e := Int.emod_nonneg (distance d period screen x) (Int.ne_of_gt p)
    have e' := Int.emod_nonneg (distance d period screen y) (Int.ne_of_gt p)
    have f := Int.emod_lt_of_pos (distance d period screen x) p
    have f' := Int.emod_lt_of_pos (distance d period screen y) p
    omega
  have := grid.pos
  by_cases n : k≤ -1
  · have h := Int.mul_le_mul_of_nonneg_right n (Int.le_of_lt grid.pos)
    rw [Int.neg_mul,Int.one_mul] at h;omega
  · have := Int.mul_nonneg (show 0≤k by omega) (Int.le_of_lt grid.pos);omega

end Circuit
end
end GSH.Terminal
