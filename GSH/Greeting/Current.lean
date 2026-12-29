module

public import GSH.Greeting.Finish

@[expose] public section

set_option autoImplicit false
namespace GSH.Terminal
noncomputable section
open Classical Mixed Mixed.PacketSpec Setup Dispatch Necklaces CountClock Wiring
variable {A M V P I J H E X Y : Type} {T : Avoider.Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {c : Nat}
variable {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {f g : High.Line A} {q v x y z Q d r δ m ℓ : Int}

variable {C : Equipment S D Q} {π : Plan J H S.tag}
    {L : Orbit.Lamp A} {a₀ : Orbit.Factors L} {clock : Clock D a₀}
    {J₀ : Instructions D M V} {role : Physical.Role K.n}
    {veto : Int → Prop} {Δ : Int → Prop}
variable {k left α Z e num step : Int} {t : S.tag}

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

variable {vid : TPoint W.Ys → B} {α₀ α₁ : Out p M V} {val : M}

variable {r₁ d₁ x₁ v₁ y₁ u₁ : Int} {trace : Int → Int} {opt : Option S.tag}
   {o₁ : Survey A} {j₁ : S.tag}

variable {z' : Int} {mark : Stamp L.Q} {χ : Block S L.Q}
  {s₀ : Short L.Q o₀.q o₀.phase} {s₁ : Short L.Q o₁.q o₁.phase}

open Mix.Tiles
variable {screen : Grid} {span : Int} {ζ : Int → Int} {c₁ x₂ : Int}

variable {good : Int → Prop} {f' g' : High.Line A} {pitch : Pitch π}
    {len len' dist mark₀ mark₁ : Int} {family : High.Family K.n}

open Mix.Period

variable {cmd : Station.Calls p M V B K.n}
   {display : Int → Prop}


variable {live : Int → Prop} {u' v' v₂ a₀' qa y' δ₀ : Int}

variable {v₀' v₁' : Int} {γ : H} {ℓ' : Int}


variable {b₁ a₂ : N.Arm} {ghost : Option S.tag} {ξ η : Int}


namespace Movement
variable {W} (placement :
  W.Movement C₁ j g x z left r m name assign t v w α e γ a₁ w₁)
include placement

theorem outward
    (region : W.Harbor f good x j g ℓ r left m)
    (send : S.F.L t v) (positive : (S.F.info t).1=.positive)
    (screen : Grid) (y : Int) (opt : Option S.tag) :
    W.Sending C₁ j g x r (x+w) v e t (some t) ∧
      W.Arriving C₁ f good screen (x+w) y t opt := by
  have start := placement.far
  have := S.width_bounds;have := W.high;have := W.wide
  have bound := region.onset;unfold gate at bound
  have read := region.spell.atNext (show ℓ≤x+w by omega)
    (show x+w+10*W.Ys≤r from start.2)
  have edge : Edge j r (x+w) (w₁.face.age N.s) :=
    placement.finishes ▸ onEdge region.finish
  exact ⟨⟨send,.inr ⟨rfl,positive,by omega,_,_,_,_,region.close,placement.source⟩⟩,
    .inr ⟨_,_,_,read,.inr ⟨positive,_,_,placement.target,edge⟩⟩⟩

theorem checked (left : S.F.L t v) (right : S.F.R t y)
    (sum : v+y=z) : authorizes C₀ π t :=
  authorization W placement.toFlight left right sum

end Movement

theorem interpreted
    (src : Inlet C₁ N W.reg j g W.step x left c₀ i v e α γ a₁)
    (target : Outlet C₁ N W.reg j g W.step r c₀ i h' w₁)
    (l : S.F.L i v) (right : S.F.R i y)
    (contact : N.Contact m pad (.long a₁) (.long w₁))
    (time : o₀.represent N j (r-(x+(v+y))))
    (enough : o₀.informed=true ∨ N.action j (r-(x+(v+y)))
      (pairedScreen C₀ i) .absent (fun _ => True)=none)
    (close : nearLead π x left) (edge : Edge j r c₀ (w₁.face.age N.s)) :
    W.Confirm C₁ o₀ j g x left r c₀ v e y α m (overhang j r c₀ (w₁.face.age N.s) α)
      pad (-pad) i γ h' a₁ w₁ := by
  have d := S.F.agree l right
  exact W.receiving src target l right contact time enough
    (W.clearEdge close ⟨d.1,d.2.1⟩ src.phase edge)

end Circuit
end
end GSH.Terminal

