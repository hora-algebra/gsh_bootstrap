module

public import GSH.Greeting.Reach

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


/-- Exact implications of the actual point and its local gate.
Only the last two conditions concern the local inner/outer test. -/
structure Inquiry (o : Survey A) (f : High.Line A) (good : Int → Prop)
    (j : Pitch π) (g : High.Line A) (x z r : Int) (i : S.tag) : Prop where
  nominal : W.look f good x z j g r
  time : o.represent N j (r-(x+z))
  shared : Shared π.d o (scene f g j.q r)
  inner : j.q≤L.Q → o.extra=true → (S.F.info i).1≠.outer
  starts : o.extra=true → j.q≤L.Q →
    Same (x+threshold S) r f g ∧ (∀ a, x+threshold S≤a → a<r → good a)

theorem inspectBoth
    (src : W.Sending C₁ j g x r c₀ v e i opt)
    (view : W.Inquiry o₀ f good j g x z r i)
    (valid : W.Arriving C₁ f good screen c₀ y t' opt)
    (scale : W.Local) (dis : W.reach+S.F.N≤π.d) (small : Digit S.F.N z) :
    W.promised o₀ i t' ∧ W.Review o₀ j screen r c₀ y i t' opt := by
  have b := scale.far
  have pre : 0≤W.reach := by have := W.size;omega
  rcases valid with ⟨off,read,test⟩ | ⟨p,g',r₁,compare,q⟩
  · have cut : c₀=x+v := by
      rcases src.mode with k|k
      · exact k.2.2
      · rw [off] at k;cases k.1
    refine ⟨W.promised_ordinary read view.nominal small cut src.live view.time scale.halo,
      W.reviewed read view.nominal small cut src.live view.shared off ?_ test⟩
    intro extra s far
    obtain ⟨word,unmarked⟩ := view.starts extra
      (Int.le_trans (Int.le_of_eq view.shared.count.symm) s.small)
    have := S.width_bounds;have := W.high;have := W.wide;have := W.tower
    have := src.range
    refine ⟨view.nominal.least,by unfold threshold;omega,?_,?_,view.nominal.stop⟩
    · exact fun _ a q => word _ (by omega) q
    · exact fun _ a q => unmarked _ (by omega) q
  obtain ⟨rfl,rfl,rfl⟩ := W.commonRight src ⟨pre,b.2⟩ small view.nominal compare
  rcases q with h|⟨k,γ,w,u,edge⟩
  · exact ⟨src.payload view.time scale.halo small h.colors,h.verdict view.shared (view.inner h.small.small)⟩
  exact ⟨src.payload view.time scale.halo small u.colors,
    W.positiveReview src dis pre small view.time view.shared k u edge⟩

end Circuit
end
end GSH.Terminal
