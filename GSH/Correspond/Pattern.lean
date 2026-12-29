module

public import GSH.Vantage.Port

@[expose] public section

set_option autoImplicit false
namespace GSH.Terminal
noncomputable section
open Classical Mixed Mixed.PacketSpec Setup Dispatch Necklaces CountClock Wiring
variable {A M V P R I J H E X Y : Type} {T : Avoider.Action A M V} {p : Param}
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

structure Shared (d : Int) (o₀ o₁ : Survey A) : Prop where
  count : o₀.q=o₁.q
  period : o₀.phase=o₁.phase
  read : Mix.Period.Same (-2*d) (4*d) o₀.letters o₁.letters

theorem transfer_short {q₀ q₁ : Int}
    (s : Short Q q₀ g) (hq : q₀=q₁) (hg : g=f) :
    ∃ y : Short Q q₁ f, s.typeOf=y.typeOf ∧ s.phase=y.phase := by
  subst q₁;subst f;exact ⟨s,rfl,rfl⟩

namespace Shared
variable (b : Shared d o₀ o₁)
include b

theorem flip : Shared d o₁ o₀ :=
  ⟨b.count.symm,b.period.symm,fun i u v => (b.read i u v).symm⟩

theorem moveCuts (h : cuts L o₀ d w) : cuts L o₁ d w := by
  unfold cuts at *
  rw [←b.count,←b.period]
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  rcases h.2.2.2 with t|t|⟨g,v,l,u,p,m⟩
  · exact .inl t
  · exact .inr (.inl t)
  · refine .inr (.inr ⟨g,v,⟨l.least,l.size,?_⟩,u,p,m⟩)
    intro i lo hi
    have := h.1;have := h.2.1
    exact (b.read i (by omega) (by omega)).symm.trans (l.agrees i lo hi)

omit b in
theorem projection {π : Plan J H S.tag} (b : Shared π.d o₀ o₁)
    (v : points C₀ π o₀ t w) : points C₀ π o₁ t w := by
  rcases v with ⟨x,m⟩ | ⟨s,l,h,k⟩
  · exact .inl ⟨by rw [←b.count];exact x,b.moveCuts m⟩
  obtain ⟨s',f,g⟩ := transfer_short s b.count b.period
  exact .inr ⟨s',l,by rw [←b.count];exact h,by rw [←f,←g];exact k⟩

end Shared
end Circuit
end
end GSH.Terminal
