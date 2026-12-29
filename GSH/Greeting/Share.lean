module

public import GSH.Shelter.Offer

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


/-- Recovered phase of a shifted heading. -/
theorem patternName
    (f : (S.F.info t).1=.positive)
    (ok : Pattern L j.q g c₀ α (C₀.params t).lamp (C₀.offset t))
    (same : Shared π.d o₀ (scene f' g j.q r))
    (s₀ : Short L.Q o₀.q o₀.phase) :
    (own C₀ t).atPhase s₀.typeOf (s₀.phase (c₀-r)) := by
  obtain ⟨s,a,b⟩ := transfer_short s₀ same.count same.period
  change Short L.Q j.q (High.shift g r) at s
  show (own C₀ t).lamp=_
  rw [a,b,(own_positive C₀ f).1]
  rcases ok with ⟨s',e,_⟩|⟨high,_,_⟩
  · change _=some ((s'.shifted r).typeOf,(s'.shifted r).phase (c₀-r))
    rw [s'.same,s'.move,show r+(c₀-r)=c₀ by omega]
    exact e
  · exact False.elim (Int.not_lt.mpr s.small high)

/-- Age at an arriving shifted contact. This check uses only the
literal right length and the claimed low count. -/
def Edge (j : Pitch π) (r c₀ y₀ : Int) :=
  -j.q≤r-c₀-j.q*y₀ ∧ r-c₀-j.q*y₀≤j.q

theorem onEdge (last : Digit j.q (r-left-j.q*m)) :
    Edge j r c₀ (rem j left m c₀) := by
  have k := Int.mul_ediv_add_emod (c₀-left) j.q
  have d := Ordinary.rem j.pos (c₀-left)
  unfold Digit at d last
  unfold Edge rem age
  rw [Int.mul_sub];omega

def nearLead (π : Plan J H S.tag) (x left : Int) :=
  -π.Z+2*π.d≤x-left ∧ x-left≤π.Z-2*π.d

theorem rangeEdge
    (size : W.reach+S.F.N≤π.d) (pre : 0≤W.reach)
    (close : nearLead π x left) (small : Digit S.F.N z)
    (d : Digit j.q α) (h : Edge j r c₀ y₀) :
    -π.Z≤overhang j r c₀ y₀ α-(x-left+z)-W.reach ∧
      overhang j r c₀ y₀ α-(x-left+z)-W.reach≤π.Z := by
  have := j.size
  unfold nearLead at close
  unfold overhang
  unfold Digit at d small
  unfold Edge at h
  omega

include W in
theorem clearEdge
    (close : nearLead π x left) (small : Digit S.F.N z)
    (d : Digit j.q α) (h : Edge j r c₀ y₀) :
    -π.Z≤overhang j r c₀ y₀ α-(x-left+z) ∧
      overhang j r c₀ y₀ α-(x-left+z)≤π.Z := by
  have := j.size;have := W.high
  unfold nearLead at close
  unfold overhang
  unfold Digit at d small
  unfold Edge at h
  omega

end Circuit
end
end GSH.Terminal

