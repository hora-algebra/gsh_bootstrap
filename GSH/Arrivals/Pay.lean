module

public import GSH.Arrivals.Small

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

namespace Actual
variable {W} (a : W.Actual C₁ o₀ j g x z left r c₀ t u e α h a₁)
include a

theorem emits (send : TPoint W.Ys → B)
    (inf : informed C₀ N B z (some o₀)=none)
    {cmd : G.J} (west : PowerTrials.West (S.X.atKey cmd) S.B t u δ m (High.cut f 0 δ))
    (arr : W.Far o₀ z t (S.east t') w ∨ W.NearHit o₀ z t (S.east t') w) :
    ∃ v, relative v=w ∧ ∀ (r' : Int) (stamp : M),
      Station.payment (T:=T) (pair (S.west t) (S.east t')) (some (send v)) stamp
        (S.issued (W.calls send none z (some o₀)) f z r' stamp) := by
  obtain ⟨v,e,q⟩ := W.output send a.anchor arr
  refine ⟨v,e,fun r' stamp => S.terminal (W.calls send none z (some o₀)) rfl ?_ q
    (west.fire z) stamp⟩
  intro i k h
  change informed C₀ N B z (some o₀)=some (i,k) at h
  rw [inf] at h;contradiction

end Actual
end Circuit
end
end GSH.Terminal
