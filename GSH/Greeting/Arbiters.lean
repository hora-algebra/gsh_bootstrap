module

public import GSH.Greeting.Examine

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


/-- A translated grid and the trustworthy observations used in a
terminal replay. No observations beyond the break are needed
when the proposal is suppressed. -/
structure Sweep (o : Survey A) (screen : Grid) (span x z r e : Int) : Prop where
  phases : W.Vantage o screen span x z
  step : 1000*W.Ys<W.step
  interval : W.reach+S.F.N≤π.d
  active : o.later=true → 2*(r-(x+z+W.reach))≥W.step
  turn : ∀ a, x-S.F.N≤a → a≤x+S.F.N+W.reach →
    screen (a+e*W.step)=(screen a).move (e*W.step)
  delayed : o.later=true →
    ∀ a, -(300*W.Ys)≤a ∧ a≤300*W.Ys → o.east a=piece S screen (r+a)

theorem clashAt
    (src : W.Sending C₁ j g x r c₀ v e i opt)
    (view : W.Inquiry o₀ f good j g x z r i)
    (orbit : W.Sweep o₀ screen span x z r e)
    (target : Receiver S screen c₀ t' y)
    (yes : o₀.later=true) :
    W.Clash o₀ j screen span x z r c₀ v e y i t' opt := by
  have b := orbit.phases
  have extent := src.seen view.nominal b.digit b.offset
  have := W.size;have := W.high;have := W.wide;have := orbit.interval
  have := b.offset
  obtain ⟨t,lo,h⟩ := src.site
  refine ⟨⟨view.time,orbit.active yes,by omega,orbit.step,h,b.digit,src.range,t,
    by omega,lo⟩,src.live,target,b,orbit.turn,orbit.delayed yes,?_⟩
  rcases src.mode with ⟨d,v,_⟩|⟨o,l,w,_,_,_,_,_,u⟩
  · exact .inl ⟨v,d⟩
  exact .inr ⟨o,l,u.lift,w,fun s => patternName l u.legal view.shared s⟩

theorem arbiter
    (h : W.Local)
    (src : W.Sending C₁ j g x r c₀ v e i opt)
    (view : W.Inquiry o₀ f good j g x z r i)
    (orbit : W.Sweep o₀ screen span x z r e)
    (target : Receiver S screen c₀ t' y)
    (valid : W.Arriving C₁ f good screen c₀ y t' opt) :
    W.coveredView o₀ z i t' := by
  obtain ⟨p,q⟩ := W.inspectBoth src view valid h orbit.interval orbit.phases.digit
  exact ⟨p,fun a => ⟨_,_,_,_,_,_,_,_,_,_,W.clashAt src view orbit target a,q⟩⟩

end Circuit
end
end GSH.Terminal

