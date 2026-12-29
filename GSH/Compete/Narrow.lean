module

public import GSH.Compete.Clash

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

open Mix.Tiles
variable {screen : Grid} {span : Int} {ζ : Int → Int} {c₁ x₂ : Int}

namespace Clash
variable {W} (b : W.Clash o₀ j screen span x z r c₀ v e y i t' opt)
include b

theorem strict (k₀ : W.Tiny o₀ s₀ t u δ mark χ)
    (a : W.verdict o₀ s₀ z u δ mark χ α₀)
    (native : opt=some i → (own C₀ t').native s₀.typeOf) :
    ∃ k, Ahead W.reg W.step r c₀ k e t u opt ∧
      r-(x+z+W.reach)=k*W.step+δ ∧ W.step<2*(r-c₀) ∧
      -(500*W.Ys)≤r-c₀-(k-e)*W.step ∧ r-c₀-(k-e)*W.step≤500*W.Ys := by
  apply b.toScope.prior (t':=i) k₀ _ a
  intro eq
  rcases b.source with h | ⟨p,tag,lift,deep,_⟩
  · exact .inl h.1
  · have d : -(300*W.Ys)≤ -δ ∧ -δ≤300*W.Ys := by
      have := k₀.ticket.2.1;have := k₀.ticket.2.2.1;omega
    have n := b.right.physical b.grid.valid
      (by have := b.grid.spread;have := b.grid.offset;omega)
      b.left (x:=x+e*W.step) (by have := b.start;omega)
    exact .inr ⟨lift,deep,t',y,b.right.1,native p,
      b.grid.landing (k:=e) (by omega) (b.atBreak _ d) n⟩

theorem separate (k₀ : W.Tiny o₀ s₀ t u δ mark χ)
    (a : W.verdict o₀ s₀ z u δ mark χ α₀)
    (first : opt=none)
    (ok : W.step<2*(r-c₀) → ¬N.banOrd ((r-c₀)/j.q))
    (size : 2*π.d≤π.Z) : False := by
  obtain ⟨_,_,_,d,_⟩ := b.strict k₀ a (by simp [first])
  subst opt
  exact ok d (W.compatible b.toScope size k₀.trigger)

theorem blocks (k₀ : W.Tiny o₀ s₀ t u δ mark χ)
    (a : W.verdict o₀ s₀ z u δ mark χ α₀)
    (native : opt=some i → (own C₀ t').native s₀.typeOf)
    (launch : W.step<2*(r-c₀) → permit N W.reg true t' y₀ W.step (r-c₀))
    (counts : opt=some i → N.banPair y₀ t i) : False := by
  obtain ⟨_,h,_,d,_⟩ := b.strict k₀ a native
  obtain ⟨f,y,guard⟩ := h.small (launch d)
  rcases b.source with e | ⟨q,_⟩
  · rw [e.2] at y;contradiction
  · have eq := Option.some.inj (y.symm.trans q)
    subst f
    exact guard (counts q)

end Clash
end Circuit
end
end GSH.Terminal
