module

public import GSH.Greeting.Depart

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


/-- A physical receiver. Only the successful numerical tests are
listed here. Agreement and unilateral layout checks are separate. -/
def Eastward (C₁ : Harness C₀ π) (f : High.Line A) (screen : Grid)
    (j : Pitch π) (g : High.Line A) (r c₀ y : Int) (t' : S.tag) :=
  W.Covered f screen j g r c₀ y t' ∨
    ((S.F.info t').1=.positive ∧ ∃ h w₁,
      Outlet C₁ N W.reg j g W.step r c₀ t' h w₁ ∧ Edge j r c₀ (w₁.face.age N.s))

def Arriving (C₁ : Harness C₀ π) (f : High.Line A) (good : Int → Prop) (screen : Grid)
    (c₀ y : Int) (t' : S.tag) (opt : Option S.tag) :=
  (opt=none ∧ W.exam f good screen c₀ t' ∧ W.restriction f good (threshold S) c₀) ∨
    (∃ j g r, Sight f good c₀ (10*W.Ys) j g r ∧ W.Eastward C₁ f screen j g r c₀ y t')

theorem commonRight
    (fromLeft : W.Sending C₁ j g x r c₀ v e i opt)
    (scale : 0≤W.reach ∧ W.reach≤π.d) (small : Digit S.F.N z)
    (read : W.look f good x z j g r)
    (compare : Sight f good c₀ (10*W.Ys) pitch g' r₁) :
    j=pitch ∧ g=g' ∧ r=r₁ := by
  apply read.identity compare
  have s := fromLeft.seen read small scale.1
  have := fromLeft.site
  have start := Int.mul_nonneg this.2.1 (Int.le_of_lt W.base.sp)
  have := fromLeft.range;have := W.high;have := W.wide
  have := read.long;have := compare.long;have := small.2;have := j.size;have := pitch.size
  omega

theorem positiveReview
    (src : W.Sending C₁ j g x r c₀ v e i opt)
    (dis : W.reach+S.F.N≤π.d) (pre : 0≤W.reach)
    (small : Digit S.F.N z)
    (rep : o₀.represent N j (r-(x+z)))
    (shared : Shared π.d o₀ (scene f g j.q r))
    (tag : (S.F.info t').1=.positive)
    (target : Outlet C₁ N W.reg j g W.step r c₀ t' γ w₁)
    (endtime : Edge j r c₀ (w₁.face.age N.s)) :
    W.Review o₀ j screen r c₀ y i t' opt := by
  have a := target.veto
  refine ⟨?_,?_⟩
  · intro b _
    rw [decide_eq_false (Int.not_le.mpr b)] at a
    exact .inr ⟨_,a⟩
  · intro _ s
    have p : j.q≤L.Q := Int.le_trans (Int.le_of_eq shared.count.symm) s.small
    rw [decide_eq_true p] at a
    obtain ⟨α,q⟩ := target.legal
    exact .inr ⟨fun _ => (patternName tag q shared s).native,
      .inl ⟨_,fun _ => a,fun d _ alert => src.measuredPair dis pre small rep endtime d alert⟩⟩

end Circuit
end
end GSH.Terminal

