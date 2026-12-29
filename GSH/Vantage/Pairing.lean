module

public import GSH.Vantage.Frames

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

theorem two_differences (grid : Valid period span screen) (p : 0<d)
    (near : x+period<y+span ∧ y+period<x+span) (k : Int) :
    Carry.Close period
      (distance d period screen (x+k)-distance d period screen x)
      (distance d period screen (y+k)-distance d period screen y) (4*d) := by
  have a := (moves grid p (x:=x+k) (y:=y+k) (by omega)).via
    (show Carry.Close period
      (distance d period screen x-distance d period screen y) (y+k-(x+k)) (2*d)
       by rw [show y+k-(x+k)=y-x by omega];exact moves grid p near)
  obtain ⟨i,f⟩ := a
  exact ⟨i,by omega⟩

theorem allowance (C₀ : Equipment S D L.Q) :
    300*G.D≤300*(C₀.guard.W S.B).stride := by
  have s : G.D≤(C₀.guard.W S.B).stride := by
    change G.D ≤ G.D*G.Φ
    simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left
      (show 1≤G.Φ by have := G.fp;omega) (Int.le_of_lt G.pos)
  omega

theorem closeness (near : Physical.Near S.F.N G.D v y z) :
    Carry.Close S.F.N (v+y) z (101*G.D) := by
  obtain ⟨i,b,l,u,x,e,rfl⟩ := near
  have m := Int.mul_le_mul_of_nonneg_left l (Int.le_of_lt G.pos)
  have n := Int.mul_le_mul_of_nonneg_left u (Int.le_of_lt G.pos)
  rw [Int.mul_neg,Int.mul_one] at m;rw [Int.mul_one] at n
  apply Carry.Close.repR
  have := G.pos
  apply Carry.Close.near <;> omega


namespace Vantage
variable {W} (a : W.Vantage o₀ screen span x z)
include a

theorem across (lift : δ=r-(x+z+W.reach)-k*W.step)
    (raw : o₀.east (-δ)=piece S screen (r+(-δ))) :
    Carry.Close S.F.N (piece S screen (x+k*W.step))
      (z+W.jump o₀ δ) (4*G.D) := by
  have := a.spread;have := a.offset;have := a.digit.2;have := a.digit.1
  have h := two_differences a.valid G.pos (x:=x) (y:=x+z+W.reach) (by omega) (k*W.step)
  rw [jump,raw,a.source _ (.inr rfl),show r+-δ=x+z+W.reach+k*W.step by omega]
  obtain ⟨i,h⟩ := h
  unfold piece
  have site : z=distance G.D S.F.N screen x := a.site
  exact ⟨i,by omega⟩

theorem landing (lift : δ=r-(x+z+W.reach)-k*W.step)
    (raw : o₀.east (-δ)=piece S screen (r+(-δ)))
    (near : Physical.Near S.F.N G.D v y (piece S screen (x+k*W.step))) :
    GuardBook.Near S.F.N (v+y) (z+W.jump o₀ δ) (300*(C₀.guard.W S.B).stride) :=
  ((closeness near).trans (a.across lift raw)).mono
    (by have := allowance C₀;have := G.pos;omega)

end Vantage
end Circuit
end
end GSH.Terminal
