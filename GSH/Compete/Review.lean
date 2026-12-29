module

public import GSH.Compete.Measurement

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

def charted (o : Survey A) (screen : Grid) (r c₀ : Int) (t' : S.tag) :=
  ∃ ζ, (∀ a, nearby S a → ζ a=piece S screen (c₀+a)) ∧ W.inspect o (r-c₀) ζ t'

/-- Triggered vetoes in the small and large period cases. All
lookups on a right are limited to a relative position supplied
by its own phased observation. -/
structure Review (o : Survey A) (j : Pitch π) (screen : Grid)
    (r c₀ y : Int) (i t' : S.tag) (opt : Option S.tag) : Prop where
  broad : L.Q<j.q → W.step<2*(r-c₀) →
    (opt=none ∧ W.charted o screen r c₀ t') ∨
      ∃ y₀, permit N W.reg false t' y₀ W.step (r-c₀)
  small : o.extra=true → ∀ s : Short L.Q o.q o.phase,
    (opt=none ∧ (W.step<2*(r-c₀) → ¬N.banOrd ((r-c₀)/j.q))) ∨
    (opt=some i → (own C₀ t').native s.typeOf) ∧
      ((∃ y₀, (W.step<2*(r-c₀) → permit N W.reg true t' y₀ W.step (r-c₀)) ∧
          (opt=some i → ∀ t, N.trigger ((o.span-W.reach)/o.q) t → N.banPair y₀ t i)) ∨
       ((S.F.info i).1≠.outer ∧ ∃ ζ, W.aperture screen r c₀ ζ ∧
          (W.step<2*(r-c₀) → W.inspect o (r-c₀) ζ t' ∧
            W.shield ζ (r-c₀) y t' s (c₀-r))))


namespace Clash
variable {W} (b : W.Clash o₀ j screen span x z r c₀ v e y i t' opt)
include b

theorem far (u : W.Review o₀ j screen r c₀ y i t' opt)
    (v : W.Far o₀ z t α₀ w) : i=t' := by
  obtain ⟨e,p⟩ := b.later v
  rcases u.broad e p with ⟨k,ζ,h,d⟩ | ⟨y₀,check⟩
  · exact b.ordinary v k h d
  · exact b.broad v check

theorem small (u : W.Review o₀ j screen r c₀ y i t' opt)
    (pos : S.F.N≤W.reach) (size : 2*π.d≤π.Z)
    (v : W.NearHit o₀ z t α₀ w) : i=t' := by
  obtain ⟨s,a,d,p,χ,k,h,_⟩ := v
  rcases u.small k.onset s with ⟨i,l⟩ | ⟨native,q⟩
  · exact False.elim (b.separate k h i l size)
  rcases q with ⟨y₀,launch,alert⟩ | ⟨p,ζ,s,c⟩
  · exact False.elim (b.blocks k h native launch (fun e => alert e t k.trigger))
  · exact b.distant k h native p pos s c

theorem no_hit (u : W.Review o₀ j screen r c₀ y i t' opt)
    (pos : S.F.N≤W.reach) (size : 2*π.d≤π.Z) (ne : i≠t') :
    W.selected (some o₀) z=none := by
  apply dite_eq_right
  rintro ⟨a,v,e,h⟩
  cases Option.some.inj e
  rcases h with f|m
  · exact ne (b.far u f)
  · exact ne (b.small u pos size m)

end Clash
end Circuit
end
end GSH.Terminal
