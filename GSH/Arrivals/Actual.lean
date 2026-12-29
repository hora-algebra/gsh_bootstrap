module

public import GSH.Terminal.Result

@[expose] public section

/-!
Actual shifted left at a terminal. The hypothetical inner
phase is in coordinates based at the observed first break.
-/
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


def error (x z r e : Int) := r-(x+z+W.reach)-e*W.step

structure Actual {C₀ : Equipment S D L.Q} {π : Plan J H S.tag}
    {N : CountClock.Machine π I Y c} (W : Circuit L C₀ N)
    (C₁ : Harness C₀ π) (o : Survey A) (j : Pitch π) (g : High.Line A)
    (x z left r c₀ : Int) (t : S.tag) (u e α : Int) (h : H) (a₁ : N.Arm) : Prop where
  shift : Wiring.Inlet C₁ N W.reg j g W.step x left c₀ t u e α h a₁
  visible : Visible S t u
  anchor : aligned S o z
  time : o.represent N j (r-(x+z))
  live : o.later=true
  epoch : o.phase=High.shift g r
  cycle : Mix.Period.Least j.q g

namespace Actual
variable {W} (a : W.Actual C₁ o₀ j g x z left r c₀ t u e α h a₁)
include a

theorem at_origin : W.guess (W.error x z r e) (c₀-r) u= -z := by
  apply W.guess_eq (x:=x) (r:=r) (k:=e)
  · unfold error;omega
  · have := a.shift.actual.cut;omega

theorem score : hitNear S o₀ z (W.guess (W.error x z r e) (c₀-r) u) := by
  rw [a.at_origin]
  exact true_hit a.anchor

theorem mark (limit : -ρ≤W.error x z r e ∧ W.error x z r e≤ρ) :
    Ticket W.reg W.step W.reach ρ o₀.span t u (W.error x z r e) := by
  exact W.receipt a.time ⟨a.visible,limit.1,limit.2,e,a.shift.lift.toProposal,by unfold error;omega⟩

theorem checked :
    Pattern L o₀.q o₀.phase (c₀-r) α (C₀.params t).lamp (C₀.offset t) := by
  rw [a.time.1,a.epoch]
  exact Pattern.covariant (by rw [show r+(c₀-r)=c₀ by omega];exact a.shift.legal) a.cycle

theorem silent (C : Equipment S D Q) (B : Type)
    (small : -π.Z≤α-(x+z-left) ∧ α-(x+z-left)≤π.Z)
    (nominal : -π.Z≤u-(x+z-x) ∧ u-(x+z-x)≤π.Z)
    (remaining : -π.Z≤r-c₀ ∧ r-c₀≤π.Z) :
    informed C N B z (some o₀)=none :=
  vacant C a.time (a.shift.actual.vacant small nominal remaining)

end Actual
end Circuit
end
end GSH.Terminal
