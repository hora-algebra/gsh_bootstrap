module

public import GSH.Shelter.Balance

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
    {a₁ w₁ : N.Arm} {H₀ : Header D M V}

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


variable {live : Int → Prop} {k₀ : Fin n} {u' v' v₂ a₀' qa y' δ₀ : Int}

/-- A fully exposed unshifted extra position. The two powers at
the low arms use the one-sided floor and complementary ceiling. -/
def Standby (f : High.Line A) (good : Int → Prop) (screen : Grid)
    (j : Pitch π) (g : High.Line A) (x z r left m k : Int)
    (role : Physical.Role K.n) (name : Call p M V) (display : Int → Prop)
    (_s : Fin n) (c₀ : Int) :=
  ∃ b t y veto, S.name b=name ∧ S.Far b veto display f x z k role t (c₀-x) (c₀-x) y ∧
    W.Covered f screen j g r c₀ y t ∧
    (∀ s : Short L.Q j.q g, (own C₀ t).atPhase s.typeOf (s.phase c₀)) ∧
    x+gate S<c₀ ∧ Sight f good c₀ (10*W.Ys) j g r ∧
    (CountClock.Machine.Sender.short (M:=N) (age j left c₀)).valid ∧
    Brief N (rem j left m c₀)

theorem standby
    (h : W.Local) (a : Digit S.F.N z)
    (u : W.Harbor f good x j g ℓ r left m)
    (loss : W.Spent (j:=j) x r m) (s : Short L.Q j.q g)
    (kind : role=.inner ∨ role=.outer)
    (hit : S.readyFar J₀ (W.pool (scene f g j.q r) r x (piece S screen))
      display f g x z k j.q L role
      (C₀.accepted s x z (W.bank (piece S screen) x z r)
        (fun h => h.banned=N.colorList j (r-(x+z)))) k₀ c₀) :
    W.Standby f good screen j g x z r left m k role J₀.call display k₀ c₀ := by
  obtain ⟨b,t,v,y,κ,name,far,_,test⟩ := hit
  have e := test.1
  subst v
  have l : S.F.L t (c₀-x) := far.west.1
  have large : 10000*S.width<c₀-x := S.B.extraLong l (by
    intro f
    change (S.F.info t).1≠_
    rw [far.kind]
    rcases kind with rfl|rfl <;> simp)
  have small : 1000*(c₀-x)<S.F.N := (S.B.leftShort l).2
  have w := S.width_bounds;have := u.space;have := W.high;have := W.wide
  have l₀ : ℓ≤c₀ := by have := u.onset;unfold gate at *;omega
  refine ⟨b,t,y,_,name,far,W.coveredAt h a (by omega) l s far test,?_,
    by unfold gate;omega,u.spell.atNext l₀ (by omega),u.spare h loss l₀ (by omega)⟩
  intro s'
  have e : x+(c₀-x)=c₀ := by omega
  exact e ▸ test.2.2.2.1

end Circuit
end
end GSH.Terminal

