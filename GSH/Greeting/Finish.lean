module

public import GSH.Greeting.Arbiters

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


theorem checked
    (h : W.Local)
    (src : W.Sending C₁ j g x r c₀ v e i opt)
    (view : W.Inquiry o₀ f good j g x z r i)
    (orbit : W.Sweep o₀ screen span x z r e)
    (target : Receiver S screen c₀ t' y)
    (valid : W.Arriving C₁ f good screen c₀ y t' opt) :
    W.Passes (some o₀) z v y i t' := by
  have grid := orbit.phases
  have := W.size;have := grid.offset
  have a := target.physical grid.valid (by have := grid.spread;omega)
    src.live (x:=x+e*W.step) (by have := src.site;omega)
  rw [piece,distance_move G.D S.F.N (orbit.turn x (by omega) (by omega)),
    ←show z=distance G.D S.F.N screen x from grid.site] at a
  refine ⟨src.live,target.1,a,h.far.1,h.large,?_⟩
  rintro _ e
  cases Option.some.inj e
  exact W.arbiter h src view orbit target valid

theorem absent
    (h : W.Local) (grid : Valid S.F.N span screen) (wide : 4*S.F.N≤span)
    (left : S.F.L i v) (target : Receiver S screen c₀ t' y)
    (origin : c₀=x+v) (site : z=piece S screen x) :
    W.Passes none z v y i t' := by
  rw [site]
  exact ⟨left,target.1,target.physical grid wide left origin,h.far.1,h.large,by simp⟩

end Circuit
end
end GSH.Terminal

