module

public import GSH.Correspond.Relative

@[expose] public section

set_option autoImplicit false
namespace GSH.Terminal
noncomputable section
open Classical Mixed Mixed.PacketSpec Setup Dispatch Necklaces CountClock Wiring
variable {A M V P I J H E X Y : Type} {T : Avoider.Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {c : Nat}
variable {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {f g : High.Line A} {q v x y z Q d u r δ m ℓ : Int}

variable {C : Equipment S D Q} {π : Plan J H S.tag}
    {L : Orbit.Lamp A} {a₀ : Orbit.Factors L} {clock : Clock D a₀}
    {J₀ : Instructions D M V} {role : Physical.Role K.n}
    {veto : Int → Prop} {Δ : Int → Prop}
variable {h : H} {k left α Z e num step : Int} {t : S.tag}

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

variable {z' : Int} {mark : Stamp L.Q} {χ : Block S L.Q}
  {s₀ : Short L.Q o₀.q o₀.phase} {s₁ : Short L.Q o₁.q o₁.phase}

/-- A unilateral test at a positive index. Nothing about the low
right mating attempt is used to decide this test. -/
def authorizes (C₀ : Equipment S D L.Q) (π : Plan J H S.tag) (t : S.tag) :=
  π.plain t=false →
    CountClock.Machine.authorized π (pairedScreen C₀ t) .absent (fun _ => True) t

theorem authorization
    (flight : Flight C₁ N W.reg j g x z left r m W.step (cover C₀ z) .absent
      name assign Δ t u w α e h a₁ w₁)
    (l : S.F.L t u) (r : S.F.R t y) (sum : u+y=z) : authorizes C₀ π t := by
  intro live
  have a := flight.checked (Y₀:=fun _ => True) trivial live
  rw [←sum,paired C₀ l r] at a
  exact a


namespace Confirm
variable {W} (b : W.Confirm C₁ o₀ j g x left r c₀ v e y α m tail pad drop i h h' a₁ w₁)
include b

theorem commands (checked : authorizes C₀ π i)
    (live : π.plain i=false) (different : a₁.tag≠w₁.tag) (B : Type) :
    informed C₀ N B (v+y) (some o₀)=some (direct S i (S.east i) none) ∧
      N.table.read m=Counter.Status.blank := by
  obtain ⟨e,q⟩ := b.source.direct b.target b.joins rfl different (checked live) b.counts b.near
  rw [b.alone,e]
  exact ⟨rfl,q⟩

theorem immediate (checked : authorizes C₀ π i)
    (live : π.plain i=false) (different : a₁.tag≠w₁.tag) (send : TPoint W.Ys → B)
    {key : G.J} (west : PowerTrials.West (S.X.atKey key) S.B i v x₁ κ (High.cut f 0 x₁)) :
    N.table.read m=Counter.Status.blank ∧ ∀ (r' : Int) (stamp : M),
      Station.payment (T:=T) (S.read i) none stamp
        (S.issued (W.calls send none (v+y) (some o₀)) f (v+y) r' stamp) := by
  obtain ⟨e,q⟩ := b.commands checked live different B
  exact ⟨q,fun r' stamp => S.inform (W.calls send none (v+y) (some o₀)) rfl
    e (west.fire (v+y)) stamp⟩

end Confirm
end Circuit
end
end GSH.Terminal
