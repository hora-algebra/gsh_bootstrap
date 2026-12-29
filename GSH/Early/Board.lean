module

public import GSH.Early.Promises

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


variable {entry : Docket S} {o' : Survey A}

namespace Circuit
variable (W : Circuit L C₀ N)
    {b' : Int} {i' : S.tag} {α₀ α₁ : Out p M V}
    {mark : Stamp L.Q} {χ : Block S L.Q}

theorem no_sample (entry : Docket S)
    (send : TPoint W.Ys → B) (mark : Option (Pulse.Directed (Call p M V) V B)) (z : Int) :
    W.early.calls entry send mark z none=W.calls send mark z none := by
  have p : W.early.selected entry none z=none := by
    apply dite_eq_right; rintro ⟨v,h,e,_⟩;contradiction
  have q : W.selected none z=none := by
    apply dite_eq_right; rintro ⟨v,h,e,_⟩;contradiction
  unfold Early.calls Circuit.calls Early.terminal Circuit.terminal
  erw [p,q] <;> rfl

def masked (j : Pitch π) (v : Int) (first last : Bool) : Docket S :=
  (if first then (W.record j v).1 else (quietDocket S).1,
   if last then (W.record j v).2 else (quietDocket S).2)

theorem real_calls (count : o₀.q=j.q) (eq : o₀.span%W.early.horizon=v%W.early.horizon)
    (send : TPoint W.Ys → B) (mark : Option (Pulse.Directed (Call p M V) V B))
    (region : Digit S.F.N z) :
    W.early.calls (W.record j v) send mark z (some o₀)=
      W.calls send mark z (some (o₀.use v)) :=
  Accuracy.calls (j:=j) ⟨count,eq,fun _ => rfl,fun _ _ _ => rfl⟩ send mark region

theorem masked_calls (count : o₀.q=j.q) (eq : o₀.span%W.early.horizon=v%W.early.horizon)
    (send : TPoint W.Ys → B) (mark : Option (Pulse.Directed (Call p M V) V B))
    (region : Digit S.F.N z) :
    W.early.calls (W.masked j v o₀.informed (o₀.extra && o₀.later && decide (j.q≤L.Q)))
      send mark z (some o₀)=W.calls send mark z (some (o₀.use v)) := by
  refine Accuracy.calls (j:=j) ⟨count,eq,?_,?_⟩ send mark region
  · intro h;simp [masked,h]
  · intro h k e;simp [masked,h,k,e]

end Circuit
end
end GSH.Terminal
