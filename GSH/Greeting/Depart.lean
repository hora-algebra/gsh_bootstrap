module

public import GSH.Greeting.Share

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


/-- The true unmarked sender, at an unshifted or deep contact.
The other shifted contacts are handled by the terminal candidate. -/
structure Sending (C₁ : Harness C₀ π) (j : Pitch π) (g : High.Line A)
    (x r c₀ v e : Int) (i : S.tag) (opt : Option S.tag) : Prop where
  live : S.F.L i v
  mode :
    (opt=none ∧ e=0 ∧ c₀=x+v) ∨
    (opt=some i ∧ (S.F.info i).1=.positive ∧ 10*W.Ys≤r-c₀ ∧
      ∃ left α γ a₁, nearLead π x left ∧ Inlet C₁ N W.reg j g W.step x left c₀ i v e α γ a₁)

namespace Sending
variable {W} (a : W.Sending C₁ j g x r c₀ v e i opt)
include a

theorem range : 0<v ∧ 1000*v<S.F.N := S.B.leftShort a.live

theorem site : c₀=x+v+e*W.step ∧ 0≤e ∧ Guards.Origin W.reg.book W.reg.m e opt := by
  rcases a.mode with ⟨rfl,rfl,rfl⟩|⟨rfl,_,_,_,_,_,_,_,a⟩
  · exact ⟨by omega,by decide,rfl⟩
  · exact ⟨a.actual.cut,Int.le_of_lt a.forward,a.origin⟩

theorem seen (h : W.look f good x z j g r)
    (small : Digit S.F.N z) (pre : 0≤W.reach) :
    4*W.Ys≤r-c₀ := by
  have q := W.wide;have := W.high;have := W.size
  rcases a.mode with ⟨_,_,rfl⟩|⟨_,_,p,_⟩
  · have := a.range;have := h.long;have := small.1;omega
  · omega

theorem payload
    (rep : o₀.represent N j (r-(x+z))) (size : S.F.N≤π.Z)
    (small : Digit S.F.N z)
    (marks : N.sufficient j (r-c₀) (omitGroup π t') (C₀.label t').banned) :
    W.promised o₀ i t' := by
  rcases a.mode with ⟨_,_,b⟩|⟨_,_,_,left,α,γ,l,close,src⟩
  · exact W.spoken rep b size small a.live (fun _ => marks)
  have u := src.phase;have := W.high;have := j.size
  unfold nearLead at close
  unfold Digit at u small
  exact W.promised_shifted rep src (by omega) size small (fun _ => marks)

theorem measuredPair
    (dis : W.reach+S.F.N≤π.d) (pre : 0≤W.reach)
    (small : Digit S.F.N z)
    (rep : o₀.represent N j (r-(x+z)))
    (endtime : Edge j r c₀ y₀)
    (shifted : opt=some i)
    (alert : N.trigger ((o₀.span-W.reach)/o₀.q) t) :
    N.banPair y₀ t i := by
  rcases a.mode with ⟨off,_,_⟩|⟨_,_,_,_,_,_,_,close,src⟩
  · rw [off] at shifted;contradiction
  exact W.measured src rep alert (W.rangeEdge dis pre close small src.phase endtime)

end Sending
end Circuit
end
end GSH.Terminal

