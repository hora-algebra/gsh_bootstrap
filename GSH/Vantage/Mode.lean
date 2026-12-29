module

public import GSH.Vantage.Receiver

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

namespace Receiver
variable (g₀ : Valid S.F.N span screen)
include g₀

theorem agree (a : Receiver S screen c₀ t y) (b : S.F.L t v)
    (place : c₀=x+v) : piece S screen x=v+y := by
  obtain ⟨l,h,k,e⟩ := S.F.agree b a.1
  obtain ⟨_,i,m,_,s,n,d,f⟩ := a
  have eq : S.F.D=G.D := rfl
  have bit := g₀.bit i
  have actual : (screen i).contains S.F.N x := by
    unfold Tile.contains Tile.finish
    unfold top at d
    by_cases flag : m=1
    · have q := f flag;have a := e q.1;rw [flag,Int.mul_one] at d
      have pos := g₀.pos;omega
    · rw [show m=0 by omega,Int.mul_zero] at d;omega
  have same := g₀.same i x actual
  unfold piece distance mode
  rw [top, same]
  unfold top at d
  by_cases flag : m=1
  · have a := e (f flag).1;rw [flag,Int.mul_one] at d
    rw [ite_eq_left (by omega),Int.one_mul];omega
  · rw [show m=0 by omega,Int.mul_zero] at d
    rw [ite_eq_right (by omega),Int.zero_mul];omega

theorem intended (b : S.F.L t v) (g : S.F.R t y)
    (place : c₀=x+v) (sum : v+y=piece S screen x)
    (tail : mode S.F.N screen x=1 → S.F.tail t=true) :
    Receiver S screen c₀ t y := by
  have rate : 0<v ∧ 1000*v<S.F.N := S.B.leftShort b
  have l := mode_bit S.F.N screen x;unfold Angular.Bit at l
  refine ⟨g,x,mode S.F.N screen x,by unfold nearby;omega,by omega,by omega,?_,?_⟩
  · unfold piece distance at sum
    rw [Int.mul_comm G.D];omega
  intro i
  refine ⟨tail i,?_⟩
  unfold mode at i
  have bit := g₀.bit x
  have inside := g₀.inside x
  unfold Tile.contains Tile.finish at inside
  split at i
  next h => unfold top at h;omega
  contradiction

end Receiver
end Circuit
end
end GSH.Terminal
