module

public import GSH.Forecast.Warnings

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

def nearby (S : Station K G) (a : Int) :=
  -S.F.N<10*a ∧ 10*a<S.F.N

/-- o is in end-relative coordinates, but the table zeta is
in right starts, so it only uses offsets with |10 j| < N. -/
def inspect (o : Survey A) (rem : Int) (zeta : Int → Int) (t' : S.tag) :=
  ∀ d a, 0<d → Rounding.Near W.step rem d → W.unwrap o d a →
    nearby S (rem+a) → ¬S.B.marked (zeta (rem+a)) t'.1

theorem supply {trace : Int → Int} (limit : 2*(bound L+1)≤G.K)
    (digit : bound L*bound L≤G.fix)
    (o : Survey A) (x r z : Int) (O : Option (Survey A)) :
    Nonempty (Pinning.Assembly.Protection S.B
      (W.pool o r x trace) (W.display O z)) :=
  S.B.protect ((W.pool_cost o r x trace).mono limit) (W.budget O z) digit

theorem intended {zeta : Int → Int}
    (u₀ : Digit S.F.N u) (cut : c₀=x+u)
    (intact : ∀ m, nearby S m → zeta m=trace (c₀+m))
    (pool : ∀ v, W.pool o₀ r x trace v → ¬S.B.marked v t'.1) :
    W.inspect o₀ (r-c₀) zeta t' := by
  intro d a _ round look near
  rw [intact _ near,show c₀+(r-c₀+a)=r+a by omega]
  apply pool
  refine ⟨d,⟨u,c₀,0,d,u₀,?_,round,by omega⟩,a,look,rfl⟩
  rw [Int.zero_mul];omega

/-- Evaluation is independent of the extensions of all readout tables
at unrequested entries. For the two letters fields see points_congr. -/
theorem inspect_congr {zeta : Int → Int}
    (intact : ∀ m, nearby S m → zeta m=trace m) :
    W.inspect o₀ v zeta t' ↔ W.inspect o₀ v trace t' := by
  constructor
  · intro a d i h k m p
    rw [←intact _ p]
    exact a d i h k m p
  · intro a d i h k m p
    rw [intact _ p]
    exact a d i h k m p

end Circuit
end
end GSH.Terminal
