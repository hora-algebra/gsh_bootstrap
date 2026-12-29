module

public import GSH.Correspond.Central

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

namespace Central
variable {W} (b : W.Central o₀ o₁ i v v' y)
include b

theorem agree (e : W.Tiny o₀ s₀ t u δ mark χ)
    (a : W.verdict o₀ s₀ (v+y) u δ mark χ α₀)
    (name : s₀.typeOf=s₁.typeOf) (phase : s₀.phase=s₁.phase) :
    W.verdict o₁ s₁ (v'+y) u δ mark χ α₀ := by
  obtain ⟨l,u₀⟩ := C₀.guard.west_exists S.B b.first
  obtain ⟨l',u₁⟩ := C₀.guard.west_exists S.B b.second
  obtain ⟨r,w₀⟩ := C₀.guard.east_exists S.B b.east
  have z := C₀.guard.knows u₀ u₁ w₀ (b.native s₀) (W.jump o₀ δ) χ
  have m := b.moves _ e.ticket.2.1 e.ticket.2.2.1
  rcases a with f | ⟨q,w,t',x,k⟩
  · left
    rw [probe,←m,←name]
    exact z.foreign _ f
  · right;refine ⟨?_,w,t',b.turns e x name phase,k⟩
    rw [probe,←m,←name]
    exact z.native _ q

theorem hit (e : W.NearHit o₀ (v+y) t α₀ w) :
    W.NearHit o₁ (v'+y) t α₀ w := by
  obtain ⟨s,u,δ,m,k,h,g,a⟩ := e
  obtain ⟨s',e,f⟩ := transfer_short s b.count b.period
  exact ⟨s',u,δ,m,k,b.reduced h e,b.agree h g e f,a⟩

theorem iff_hit : W.NearHit o₀ (v+y) t α₀ w ↔ W.NearHit o₁ (v'+y) t α₀ w :=
  ⟨b.hit,b.reverse.hit⟩

end Central
end Circuit
end
end GSH.Terminal
