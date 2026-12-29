module

public import GSH.Vantage.Pairing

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

namespace Vantage
variable {W} (a : W.Vantage o₀ screen span x z)
include a

/-- The earlier view uses the true right angular coordinate and
a relative count. Its difference is close to the candidate's even
when the two contacts are far apart. -/
theorem difference
    (count : r-(x+z+W.reach)=k*W.step+δ)
    (rate : 0<v ∧ 1000*v<S.F.N)
    (origin : c₀=x+v+e*W.step)
    (right : S.F.R t' y)
    (raw : o₀.east (-δ)=piece S screen (r+(-δ)))
    (host : trace (y+W.reach)=piece S screen (c₀+(y+W.reach)))
    (remote : trace (y+W.reach+(k-e)*W.step)=
      piece S screen (c₀+(y+W.reach+(k-e)*W.step)))
    (stable : screen (x+z+W.reach+e*W.step)=(screen (x+z+W.reach)).move (e*W.step)) :
    GuardBook.Near S.F.N (W.jump o₀ δ) (W.delta trace y (k-e))
      (300*(C₀.guard.W S.B).stride) := by
  have h := a.spread;have := a.offset;have := a.digit.2;have := a.digit.1
  have y₀ := S.F.right right
  have j : r+-δ=x+z+W.reach+e*W.step+(k-e)*W.step := by rw [Int.sub_mul];omega
  have q := two_differences a.valid G.pos
    (x:=x+z+W.reach+e*W.step) (y:=c₀+(y+W.reach)) (by omega) ((k-e)*W.step)
  rw [distance_move G.D S.F.N stable] at q
  rw [jump,raw,j,a.source _ (.inr rfl),delta,remote,host,
    show c₀+(y+W.reach+(k-e)*W.step)=c₀+(y+W.reach)+(k-e)*W.step by omega]
  exact q.mono (by have := allowance C₀;have := G.pos;omega)

theorem switch
    (count : r-(x+z+W.reach)=k*W.step+δ)
    (rate : 0<v ∧ 1000*v<S.F.N)
    (origin : c₀=x+v+e*W.step)
    (right : S.F.R t' y)
    (band : S.F.N≤W.reach ∧ W.reach≤π.d)
    (limit : -(300*W.Ys)≤δ ∧ δ≤300*W.Ys)
    (raw : ∀ i, -(300*W.Ys)≤i ∧ i≤300*W.Ys → o₀.east i=piece S screen (r+i))
    (visible : ∀ i, 0≤i ∧ i≤2*π.d → trace i=piece S screen (c₀+i))
    (deep : ∀ i, -(505*W.Ys)≤c₀+i-r ∧ c₀+i-r≤505*W.Ys →
      trace i=piece S screen (c₀+i))
    (stable : screen (x+z+W.reach+e*W.step)=(screen (x+z+W.reach)).move (e*W.step)) :
    GuardBook.Near S.F.N (W.jump o₀ δ) (W.delta trace y (k-e))
      (300*(C₀.guard.W S.B).stride) := by
  have := S.F.right right
  have := W.high
  apply a.difference count rate origin right (raw _ (by omega)) (visible _ (by omega)) _ stable
  apply deep
  have := W.wide;have := W.size
  have := a.digit.1;have := a.digit.2
  rw [Int.sub_mul];omega

end Vantage
end Circuit
end
end GSH.Terminal
