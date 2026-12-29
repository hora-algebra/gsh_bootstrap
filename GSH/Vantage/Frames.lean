module

public import GSH.Vantage.Scalar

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

def piece (S : Station K G) (screen : Grid) := distance G.D S.F.N screen

def window (S : Station K G) (reach b : Int) :=
  -(2*S.F.N)≤b ∧ b≤2*S.F.N ∨ b=reach

theorem bounded (u₀ : Digit S.F.N z) (near : center S z b) :
    -(2*S.F.N)≤b ∧ b≤2*S.F.N := by
  have := diameter near (centered S z)
  have := u₀.1;have := u₀.2;omega

structure Vantage (o : Survey A) (screen : Grid) (span x z : Int) : Prop where
  valid : Valid S.F.N span screen
  spread : 4*S.F.N+W.reach≤span
  offset : 0≤W.reach
  digit : Digit S.F.N z
  site : z=piece S screen x
  source : ∀ b, window S W.reach b → o.head b=piece S screen (x+z+b)

namespace Vantage
variable {W} (a : W.Vantage o₀ screen span x z)
include a

theorem steady : aligned S o₀ z := by
  obtain ⟨l,h⟩ := a.digit
  constructor
  · rw [a.source _ (.inl (bounded a.digit (centered S z))),
      show x+z+-z=x by omega,←a.site]
  · intro c k ca ka e
    have d := diameter ca ka
    have := a.spread;have := a.offset
    rw [a.source _ (.inl (bounded a.digit ca)),
      a.source _ (.inl (bounded a.digit ka))] at e
    have eq := locked a.valid G.pos (by omega) (by constructor<;>omega) e
    omega

theorem honor (rate : 0<v ∧ 1000*v<S.F.N)
    (atc : c₀=x+v+e*W.step)
    (table : ∀ b, nearby S b → trace b=piece S screen (c₀+b))
    (translated : ∀ q, x-S.F.N≤q → q≤x+S.F.N →
      screen (q+e*W.step)=(screen q).move (e*W.step)) :
    ∀ b, center S z b → o₀.head b=trace (b+z-v) := by
  intro b cb
  have d := diameter cb (centered S z)
  have j : nearby S (b+z-v) := by unfold nearby;omega
  rw [a.source _ (.inl (bounded a.digit cb)),table _ j,
    show c₀+(b+z-v)=x+z+b+e*W.step by omega]
  exact (distance_move G.D S.F.N (translated (x+z+b) (by omega) (by omega))).symm

end Vantage
end Circuit
end
end GSH.Terminal
