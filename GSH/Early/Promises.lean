module

public import GSH.Early.Seam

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


variable {entry : Docket S} {o' : Survey A}

namespace Circuit
variable (W : Circuit L C₀ N)
    {b' : Int} {i' : S.tag} {α₀ α₁ : Out p M V}
    {mark : Stamp L.Q} {χ : Block S L.Q}

namespace Accuracy
variable {W} (R : W.Accuracy o₀ j v entry)
include R

theorem retained :
    W.early.closure entry (some o₀) z=W.closure (some (o₀.use v)) z := by
  funext y;apply propext
  have a : W.early.emitted entry o₀ z y.1 y.2.1 y.2.2 ↔
      W.emitted (o₀.use v) z y.1 y.2.1 y.2.2 :=
    or_congr (W.reduceFar R.residue) R.hit
  constructor
  · rintro ⟨b,c,d⟩;cases Option.some.inj c; exact ⟨_,rfl,a.mp d⟩
  · rintro ⟨b,c,d⟩;cases Option.some.inj c; exact ⟨_,rfl,a.mpr d⟩

omit R in
def selectOne {X : Type} (p : X → Prop) : Option X :=
  if h : ∃ x, p x then some (Classical.choose h) else none

theorem choose :
    W.early.selected entry (some o₀) z=W.selected (some (o₀.use v)) z :=
  congrArg selectOne R.retained

theorem early_inquiry (B : Type) (region : Digit S.F.N z) :
    Early.inquiry S B entry z (some o₀)=informed C₀ N B z (some (o₀.use v)) := by
  cases e : o₀.informed
  · rw [not_stated C₀ N B z (show (o₀.use v).informed=false from e)]
    simp [Early.inquiry,e]
  · have rep : (o₀.use v).represent N j v := ⟨R.count,rfl⟩
    rw [stated C₀ B z rep e]
    have h : o₀.informed=true ∧ 0≤z ∧ z≤S.F.N := ⟨e,region.1,Int.le_of_lt region.2⟩
    simp only [Early.inquiry,Option.bind_some,dite_eq_left h,R.active e,record,stored]
    rfl

theorem calls (send : TPoint W.Ys → B) (mark : Option (Pulse.Directed (Call p M V) V B))
    (region : Digit S.F.N z) :
    W.early.calls entry send mark z (some o₀)=W.calls send mark z (some (o₀.use v)) := by
  unfold Early.calls Circuit.calls Early.terminal
  erw [R.early_inquiry B region,R.choose] <;> rfl

end Accuracy
end Circuit
end
end GSH.Terminal
