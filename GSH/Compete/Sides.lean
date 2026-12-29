module

public import GSH.Compete.Narrow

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

def aperture (screen : Grid) (r c₀ : Int) (ζ : Int → Int) :=
  (∀ a, nearby S a → ζ a=piece S screen (c₀+a)) ∧
  (∀ a, 0≤a ∧ a≤2*π.d → ζ a=piece S screen (c₀+a)) ∧
  (∀ a, -(505*W.Ys)≤c₀+a-r ∧ c₀+a-r≤505*W.Ys →
    ζ a=piece S screen (c₀+a))


namespace Clash
variable {W} (b : W.Clash o₀ j screen span x z r c₀ v e y i t' opt)
include b

theorem oriented (k₀ : W.Tiny o₀ s₀ t u δ mark χ) :
    some t=opt → (S.F.info i).1=.positive ∧ t=i ∧ s₀.phase (c₀-r)=mark := by
  intro eq
  rcases b.source with p | ⟨h,l,_,_,k⟩
  · rw [p.2] at eq;contradiction
  · have s := Option.some.inj (eq.trans h)
    subst t
    exact ⟨l,rfl,(Prod.mk.inj (Option.some.inj ((k s₀).symm.trans k₀.name))).2⟩

theorem distant (k₀ : W.Tiny o₀ s₀ t u δ mark χ)
    (a : W.verdict o₀ s₀ z u δ mark χ α₀)
    (native : opt=some i → (own C₀ t').native s₀.typeOf)
    (clear : (S.F.info i).1≠.outer)
    (range : S.F.N≤W.reach)
    (view : W.aperture screen r c₀ ζ)
    (test : W.step<2*(r-c₀) → W.inspect o₀ (r-c₀) ζ t' ∧
      W.shield ζ (r-c₀) y t' s₀ (c₀-r)) : i=t' := by
  obtain ⟨k,h,m,d,_⟩ := b.strict k₀ a native
  have q : -(300*W.Ys)≤δ ∧ δ≤300*W.Ys := ⟨k₀.ticket.2.1,k₀.ticket.2.2.1⟩
  have e := b.grid.switch m b.rate b.start b.right.1 ⟨range,b.near.2⟩
    q b.atBreak view.2.1 view.2.2
    (b.turn _ (by have := b.digit.1;have := b.near.1;have := W.size;omega)
      (by have := b.digit.2;omega))
  exact b.toScope.arbitration k₀ a h m (b.oriented k₀) clear b.left b.right.1 b.angle ζ
    (test d).1 (b.honest view.1) (test d).2 e

end Clash
end Circuit
end
end GSH.Terminal
