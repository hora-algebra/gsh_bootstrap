module

public import GSH.Correspond.Alternatives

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

structure Central (o₀ o₁ : Survey A) (i : S.tag) (v v' y : Int)
    : Prop extends Exposed S π.d o₀ o₁ (v+y) (v'+y) where
  first : S.F.L i v
  second : S.F.L i v'
  east : S.F.R i y
  span : o₀.span%order N=o₁.span%order N
  onset : o₀.extra=o₁.extra
  moves : ∀ δ, -(300*W.Ys)≤δ → δ≤300*W.Ys → W.jump o₀ δ=W.jump o₁ δ
  native : ∀ s : Short L.Q o₀.q o₀.phase, (own C₀ i).native s.typeOf


namespace Central
variable {W} (b : W.Central o₀ o₁ i v v' y)
include b

theorem reverse : W.Central o₁ o₀ i v' v y := by
  refine ⟨b.toExposed.reverse,b.second,b.first,b.east,b.span.symm,b.onset.symm,
    fun δ a h => (b.moves δ a h).symm,?_⟩
  intro s
  obtain ⟨s',same,_⟩ := transfer_short s b.count.symm b.period.symm
  rw [same];exact b.native _

theorem equalGate (s : Short L.Q o₀.q o₀.phase) (d : o₀.q≤π.d) :
    N.trigger ((o₀.span-W.reach)/o₀.q) t ↔ N.trigger ((o₁.span-W.reach)/o₁.q) t := by
  have e : o₀.represent N (⟨o₀.q,s.least.1,d⟩ : Pitch π) o₁.span := ⟨rfl,b.span⟩
  rw [e.test,←b.count]

theorem reduced (e : W.Tiny o₀ s₀ t u δ mark χ)
    (name : s₀.typeOf=s₁.typeOf) : W.Tiny o₁ s₁ t u δ mark χ := by
  exact ⟨b.live ▸ e.live,b.onset ▸ e.onset,b.count ▸ e.size,
    Ticket.change W.base b.span e.ticket,
    (b.equalGate s₀ e.size).mp e.trigger,by rw [←name];exact e.name,e.opened⟩

theorem turns (e : W.Tiny o₀ s₀ t u δ mark χ)
    (x₀ : W.AtEnd o₀ s₀ (v+y) u δ mark w t')
    (name : s₀.typeOf=s₁.typeOf) (phase : s₀.phase=s₁.phase) :
    W.AtEnd o₁ s₁ (v'+y) u δ mark w t' := by
  have h := x₀.last;have d := e.size
  exact ⟨by rw [←b.count];exact h,by rw [←phase];exact x₀.phase,
    b.toExposed.repeatHit x₀.compare,by rw [←name];exact x₀.native,
    by rw [←name];exact x₀.next,by rw [←b.bare w (by omega) (by omega)];exact x₀.right⟩

end Central
end Circuit
end
end GSH.Terminal
