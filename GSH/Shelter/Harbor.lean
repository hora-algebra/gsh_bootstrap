module

public import GSH.Lookout.Barriers

@[expose] public section

/-!
Numerical and geometric hypotheses on an intended unchanged
interval. A harbor records the literal departure, the aligned
run used by the low clock and the small count bound. Its
testing start need not be the first letter of the power.
-/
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

structure Harbor (f : High.Line A) (good : Int → Prop) (x : Int)
    (j : Pitch π) (g : High.Line A) (ℓ r left m : Int) : Prop where
  spell : Sight f good ℓ (100*W.Ys) j g r
  onset : x≤ℓ ∧ ℓ≤x+gate S
  position : left<ℓ+j.q
  close : -π.Z+2*π.d≤x-left ∧ x-left≤π.Z-2*π.d
  finish : Digit j.q (r-left-j.q*m)
  short : N.s.theta m<1000
  lined : L.Q<j.q → L.enters j.q g left

/-- Everything requested externally when passing from a literal
ordinary loss to the actual large support. -/
def Prospects (f : High.Line A) (good live : Int → Prop) (x : Int) :=
  ∀ (a len : Int) (j : Pitch π) (g : High.Line A), x≤a → a≤x+gate S →
    100*W.Ys≤len → literal f live a len j g →
    ∃ r left m, a+len≤r ∧ W.Harbor f good x j g a r left m

structure Local (W : Circuit L C₀ N) : Prop where
  prep : L.Q≤G.pad
  spare : 1000*W.Ys≤π.Z
  packets : 9<c
  budget : Budget G L n
  room : Station.margin L π.d W.num≤π.Z
  far : S.F.N≤W.reach ∧ W.reach≤π.d

namespace Local
variable {W} (h : W.Local)
include h

theorem large : 2*π.d≤π.Z :=
  by have := W.wide;have := W.high;have := W.size;have := h.spare;omega

theorem halo : S.F.N≤π.Z := by have := h.large;have := W.high;have := W.size;omega

theorem short : L.Q≤S.width := by
  have a : G.pad<S.F.a := S.B.lower_bound
  have := S.width_bounds;have := h.prep
  unfold Station.width at *
  omega

theorem allowance : L.k+12*L.b≤S.width := Int.le_trans L.look h.short

theorem safe : 1000*W.Ys≤N.s.C := Int.le_trans h.spare N.nearC

end Local

namespace Harbor
variable {W} (u : W.Harbor f good x j g ℓ r left m)
include u

theorem field (local₀ : W.Local) (long : 30*N.s.C≤m) (a : Digit S.F.N z) :
    Field N j L W.num x z left ℓ r m := by
  refine ⟨long,u.short,W.high,local₀.room,?_,u.close,?_,?_,a⟩
  · have := local₀.large;have := W.high;have := W.size;omega
  · have := u.close;have := u.onset;have := S.width_bounds;have := W.high
    unfold gate at *
    omega
  · have := local₀.large;have := u.finish.1;have := u.finish.2;have := j.size
    have := j.pos;omega

theorem space : x+100*W.Ys≤r := by have := u.spell.long;have := u.onset;omega

theorem endroom (h : W.Local) : S.farEnd L π.d x r := by
  have := u.space;have := h.allowance;have := S.width_bounds;have := W.wide
  have := W.high;have := L.bp
  unfold Station.farEnd
  omega

end Harbor
end Circuit
end
end GSH.Terminal

