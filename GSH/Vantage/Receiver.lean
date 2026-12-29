module

public import GSH.Vantage.Switch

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

def raw (S : Station K G) (screen : Grid) (c : Int) :=
  top S.F.N screen c-1-c

/-- At an actual high receiver. The candidate tile need only be
read on a fixed delayed-grid window about c. -/
def Receiver (S : Station K G) (screen : Grid) (c : Int) (t : S.tag) (y : Int) :=
  S.F.R t y ∧ ∃ i η, nearby S (i-c) ∧ 0≤η ∧ η≤1 ∧
    y=top S.F.N screen i-1-c+G.D*η ∧
    (η=1 → S.F.tail t=true ∧ (screen i).extra=1)

namespace Receiver
variable (a : Receiver S screen c₀ t' y) (g₀ : Valid S.F.N span screen)
    (wide : 4*S.F.N≤span)
include a g₀ wide

theorem permitted : Right S (raw S screen c₀) t' := by
  obtain ⟨p,i,m,v,l,h,e,h'⟩ := a
  unfold nearby at v
  obtain ⟨k,d,s,p₀,p₁⟩ := g₀.drift (x:=i) (y:=c₀) (by omega)
  refine ⟨y,m,p,l,h,d,p₀,p₁,?_⟩
  apply Carry.Close.congr
  refine ⟨k,?_⟩
  unfold raw;unfold top at *;omega

theorem physical (L₀ : S.F.L t u) (atc : c₀=x+u) :
    Physical.Near S.F.N G.D u y (piece S screen x) := by
  obtain ⟨p,i,m,v,l,h,e,h'⟩ := a
  have b : 0<u ∧ 1000*u<S.F.N := S.B.leftShort L₀
  unfold nearby at v
  obtain ⟨k,d,s,p₀,p₁⟩ := g₀.drift (x:=x) (y:=i) (by omega)
  have flag := mode_bit S.F.N screen x
  unfold Angular.Bit at flag
  refine ⟨mode S.F.N screen x-m,d,by omega,by omega,by omega,by omega,?_⟩
  have res : piece S screen x=u+y+(G.D*(mode S.F.N screen x-m)+d)+k*S.F.N := by
    rw [Int.mul_sub,Int.mul_comm G.D (mode S.F.N screen x)]
    unfold piece;unfold distance;unfold top at *
    omega
  have digit : 0≤piece S screen x ∧ piece S screen x<S.F.N := by
    have b₀ := g₀.bounds x;have d := G.pos
    have guard : G.D≤S.F.N := by
      apply Int.le_of_dvd g₀.pos
      change G.D∣S.B.F.N
      rw [S.B.total];exact Int.dvd_mul_right ..
    unfold piece distance mode top
    split <;> omega
  exact (Int.emod_eq_of_lt digit.1 digit.2).symm.trans
    (by rw [res,Int.add_mul_emod_self_right])

end Receiver
end Circuit
end
end GSH.Terminal
