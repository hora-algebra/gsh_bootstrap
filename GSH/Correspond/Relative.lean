module

public import GSH.Correspond.Deep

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

theorem Scope.recenter {W : Circuit L C₀ N}
    (b : W.Scope (j:=j) o₁ x₁ z' r₁ d₁ v' k' opt)
    (gap : r-c₀=r₁-d₁) : W.Scope (j:=j) o₁ (x₁+(r-r₁)) z' r c₀ v' k' opt :=
  ⟨by rw [show r-(x₁+(r-r₁)+z')=r₁-(x₁+z') by omega];exact b.reading,
    by have := b.whole;omega,b.near,b.stage,b.origin,b.digit,b.rate,
    by have := b.start;omega,by have := b.reaches;omega,b.lift⟩

variable {g₁ : High.Line A} {left₁ α₁' m₁ pad₁ tail₁ drop₁ : Int}
    {k₁ : H} {a₂ : N.Arm}


namespace Confirm
variable {W} (b : W.Confirm C₁ o₀ j g x left r c₀ v e y α m tail pad drop i h h' a₁ w₁)
include b

theorem replay
    (other : W.Confirm C₁ o₁ j g₁ x₁ left₁ r₁ d₁ v' k' y α₁' m₁ tail₁ pad₁ drop₁
      i k₁ h' a₂ w₁)
    (send : TPoint W.Ys → B) (mark₀ : Option (Pulse.Directed (Call p M V) V B))
    (gap : r-c₀=r₁-d₁) (align : π.plain i=false → tail=tail₁)
    (safe : π.plain i=true ∨ a₁.tag=w₁.tag)
    (safe' : π.plain i=true ∨ a₂.tag=w₁.tag)
    (range : 0≤W.reach ∧ W.reach≤π.d)
    (tower : 1000*W.Ys<W.step)
    (deep : 10*W.Ys≤r-c₀)
    (live : o₀.later=o₁.later)
    (rec : o₀.later=true →
      Exposed S π.d o₀ o₁ (v+y) (v'+y) ∧
      S.exactTests i (W.display (some o₀) (v+y)) (v+y) y ∧
      (S.F.info i).1=.positive ∧
      W.rechecks o₀ o₁ (v+y) (v'+y)) :
    W.calls send mark₀ (v+y) (some o₀)=W.calls send mark₀ (v'+y) (some o₁) := by
  have e : proposal C₁ N j i w₁ h' c₀ r y tail=
      proposal C₁ N j i w₁ h' d₁ r₁ y tail₁ := by
    unfold proposal;split
    · rw [show r-(c₀+y)=r₁-(d₁+y) by omega]
    next h => rw [align (by simpa using h)]
  rw [calls,calls,b.on safe,other.on safe',e]
  congr 1
  cases on : o₀.later
  · rw [terminal,terminal,W.vacantBallot on,W.vacantBallot (live.symm.trans on)]
  · obtain ⟨a,m,k,p⟩ := rec on
    have agree : W.promise i o₀ (v+y) y := fun _ => ⟨by simp [k],m⟩
    have f : L.Q<j.q → permit N W.reg false i (w₁.face.age N.s) W.step (r-c₀) := by
      intro h
      have f := b.target.veto
      rw [decide_eq_false (Int.not_le_of_gt h)] at f;exact f
    exact (W.shiftAgreement a (b.scope range tower deep)
      ((other.scope range tower (by omega)).recenter gap) rfl rfl deep f other.left_ok agree).fixed p send

end Confirm
end Circuit
end
end GSH.Terminal
