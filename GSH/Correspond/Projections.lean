module

public import GSH.Correspond.Pattern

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

theorem shared_inspection (read : Shared π.d o₀ o₁)
    (test : W.inspect o₁ v trace t) :
    W.inspect o₀ v trace t := by
  rintro d a yes m ⟨i,opt,w,h,y,l⟩ near
  exact test d a yes m ⟨i,opt,w,h,read.projection y,l⟩ near

structure Exposed (S : Station K G) (d : Int) (o₀ o₁ : Survey A) (z z' : Int)
    : Prop extends Shared d o₀ o₁ where
  live : o₀.later=o₁.later
  top : S.B.top z=S.B.top z'
  signals : S.B.Same z z'
  head : ∀ i, center S z i → o₀.head i=o₁.head i
  bare : ∀ i, -2*d≤i → i≤0 → o₀.bare i=o₁.bare i

namespace Exposed
variable (b : Exposed S d o₀ o₁ z z')
include b

theorem area {i : Int} : center S z i ↔ center S z' i := by
  unfold center;rw [b.top]

theorem repeatHit (h : hitNear S o₀ z b') : hitNear S o₁ z' b' := by
  refine ⟨b.area.mp h.1,?_⟩
  rw [←b.head _ h.1]
  exact ⟨b.signals.1.symm.trans h.2.1,b.signals.2.symm.trans h.2.2⟩

theorem reverse : Exposed S d o₁ o₀ z' z :=
  ⟨b.toShared.flip,b.live.symm,b.top.symm,⟨b.signals.1.symm,b.signals.2.symm⟩,
    fun i h => (b.head i (b.area.mpr h)).symm,
    fun i l h => (b.bare i l h).symm⟩

end Exposed

theorem bare_exposure (read : Shared d o₀ o₁)
    (live : o₀.later=o₁.later)
    (left : S.F.L i v) (left' : S.F.L i v') (right : S.F.R i y)
    (head : ∀ k, center S z k → o₀.head k=o₁.head k)
    (bare : ∀ k, -2*d≤k → k≤0 → o₀.bare k=o₁.bare k)
    (sum : v+y=z) (sum' : v'+y=z') :
    Exposed S d o₀ o₁ z z' := by
  subst z;subst z'
  exact ⟨read,live,S.B.fixedTop left left' right,
    S.B.equalSignal left left' right,head,bare⟩

end Circuit
end
end GSH.Terminal
