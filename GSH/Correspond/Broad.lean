module

public import GSH.Correspond.Projections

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

def delivered (o : Survey A) (t : S.tag) (u δ : Int) :=
  o.later=true ∧ L.Q<o.q ∧ Ticket W.reg W.step W.reach (4*π.d) o.span t u δ

structure Broad (o₀ o₁ : Survey A) (z z' : Int)
    : Prop extends Exposed S π.d o₀ o₁ z z' where
  ready : ∀ t u δ, W.delivered o₀ t u δ ↔ W.delivered o₁ t u δ
  pin : L.Q<o₀.q →
    Pinning.passes S.B.W.P.A (W.display (some o₀) z) (z/G.D)=
    Pinning.passes S.B.W.P.A (W.display (some o₀) z) (z'/G.D)


namespace Broad
variable {W} (b : W.Broad o₀ o₁ z z')
include b


theorem transfer (h : W.Listed o₀ z t u δ w) : W.Listed o₁ z' t u δ w := by
  obtain ⟨m,v,g⟩ := (b.ready t u δ).mp ⟨h.live,h.large,h.ticket⟩
  refine ⟨m,v,by rw [←b.count];exact h.size,g,b.toShared.moveCuts h.position,?_ ,
    b.toExposed.repeatHit h.compare⟩
  rw [←b.count,←b.period];exact h.phase

theorem previous (h : W.Listed o₁ z' t u δ w) : W.Listed o₀ z t u δ w := by
  obtain ⟨m,v,g⟩ := (b.ready t u δ).mpr ⟨h.live,h.large,h.ticket⟩
  refine ⟨m,v,by rw [b.count];exact h.size,g,b.toShared.flip.moveCuts h.position,?_ ,
    b.toExposed.reverse.repeatHit h.compare⟩
  rw [b.count,b.period];exact h.phase

theorem equalDisplay : W.display (some o₀) z=W.display (some o₁) z' := by
  funext a;apply propext
  constructor
  · rintro ⟨_,e,t,u,δ,w,y,g⟩
    cases Option.some.inj e
    refine ⟨_,rfl,t,u,δ,w,b.transfer y,?_⟩
    rw [heading,←b.head _ y.compare.1];exact g
  · rintro ⟨_,e,t,u,δ,w,y,g⟩
    cases Option.some.inj e
    refine ⟨_,rfl,t,u,δ,w,b.previous y,?_⟩
    rw [heading,b.head _ (b.previous y).compare.1];exact g

theorem reverse : W.Broad o₁ o₀ z' z :=
  ⟨b.toExposed.reverse,fun t u δ => (b.ready t u δ).symm,by
    intro m
    rw [←b.equalDisplay,←b.pin (by rw [b.count];exact m)]⟩

theorem pass (h : W.survives o₀ z t u δ w) : W.survives o₁ z' t u δ w := by
  refine ⟨b.transfer h.1,?_⟩
  rw [←b.equalDisplay,←b.pin h.1.large,heading,←b.head _ h.1.compare.1]
  exact h.2

theorem arrives (h : W.Far o₀ z t α₀ w) : W.Far o₁ z' t α₀ w := by
  obtain ⟨u,δ,i,k,g,a⟩ := h
  refine ⟨_,_,_,b.pass k,?_,a⟩
  have m := k.1.position.1
  rw [←b.bare w (by omega) k.1.position.2.1];exact g

end Broad
end Circuit
end
end GSH.Terminal
