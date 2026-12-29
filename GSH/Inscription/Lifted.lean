module

public import GSH.Inscription.Positive
public import GSH.Shelter.Motion

@[expose] public section

/-! A displaced offer with a separately prescribed early label. -/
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



variable (μ : Inscription.Labels C₀ X) (ξ : X)

def LiftedAt (C₁ : Harness C₀ π) (f : High.Line A) (good : Int → Prop)
    (j : Pitch π) (g : High.Line A) (x z r left m : Int)
    (name : Call p M V) (display : Int → Prop) (assign : S.tag → Int → Int → Y)
    (_s : Fin n) (c₀ : Int) :=
  ∃ b t v y κ α e γ a₁ w₁ veto, μ.stamp t=ξ ∧ S.name b=name ∧
    S.Far b veto display f x z (S.F.lev K.n).L .positive t v (c₀-x) y ∧
    (L.Q<j.q → L.allowed j.q g c₀ κ) ∧
    W.Movement C₁ j g x z left r m name assign t v (c₀-x) α e γ a₁ w₁ ∧
    Sight f good c₀ (10*W.Ys) j g r

theorem liftedAt (h : W.Local) (a : Digit S.F.N z)
    (clock : Clock D a₀) (common : Pilot.Common a₀ π.d K.τ W.num)
    (room : S.Room L f x π.d δ)
    (u : W.Harbor f good x j g ℓ r left m) (long : 30*N.s.C≤m)
    (fresh : j.q≤L.Q → ¬N.backup m)
    (J₀ : Instructions D M V) (O : Option (Survey A))
    (C₁ : Harness C₀ π) (assign : S.tag → Int → Int → Y) :
    Nonempty (clock.Spares J₀.requests f δ π.d 0
      (W.LiftedAt μ ξ C₁ f good j g x z r left m J₀.call (W.display O z) assign)) := by
  have w := S.width_bounds;have := W.high;have := W.wide;have := h.allowance
  have e := u.space;have := u.onset.2;unfold gate at this
  have := L.bp;have := W.size;have := j.size
  have s : Orbit.Stretch L f g j.q π.d ℓ r :=
    ⟨u.spell.least,j.size,u.spell.word,fun _ =>
      ⟨x+S.F.N,by omega,by omega,room.marks _ ⟨by omega,by omega⟩⟩⟩
  have span := room.wide
  have space : 3*(L.k+j.q)≤δ := by omega
  have wide : π.d≤Clock.trigger δ := by unfold Clock.trigger;omega
  have v : Mix.Small (fun _ : Int => False) G.K := Mix.Small.empty (fun _ h => h)
  obtain ⟨protection⟩ := S.B.protect v (W.budget O z) h.budget.digit
  obtain ⟨seats⟩ := Wiring.shiftedAt (clock:=clock) (J₀:=J₀) μ ξ C₁
    (cover C₀ z) .absent assign (u.field h long a) h.packets fresh
    (Wiring.two_centers W.long x r) common W.base s space wide u.lined
    (.ofDigit a) protection W.long (by have := h.budget.late;omega)
  refine ⟨seats.weaken ?_⟩
  rintro slot c₀ ⟨b,t,v,y,κ,call,far,allowed,label,α,e',γ,a₁,w₁,ok⟩
  have use := W.moving u h ok
  have := use.far
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,label,call,far,allowed,use,
    u.spell.atNext (by omega) (by omega)⟩

end Circuit
end
end GSH.Terminal
