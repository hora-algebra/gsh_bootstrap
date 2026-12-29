module

public import GSH.Lookout.Retain

@[expose] public section

/-!
Integer version of a literal reading. Good sites are those with
unmarked actual letters. At a nonletter, a mark or a failed
comparison the scan stops at the current index.
-/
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

variable {good : Int → Prop} {f' g' : High.Line A} {pitch : Pitch π}
    {len len' dist mark₀ mark₁ : Int} {family : High.Family K.n}

open Mix.Period

/-- First break of a periodic suffix of the indicated minimum length. -/
structure Sight (f : High.Line A) (good : Int → Prop) (x len : Int)
    (j : Pitch π) (g : High.Line A) (r : Int) : Prop where
  least : Least j.q g
  long : x+len≤r
  word : Same x r f g
  clean : ∀ a, x≤a → a<r → good a
  stop : good r → f r≠g r

namespace Sight
variable (a : Sight f good x len j g r)
include a

theorem atNext (h : x≤x₁) (far : x₁+len'≤r) : Sight f good x₁ len' j g r :=
  ⟨a.least,far,fun i p q => a.word i (by omega) q,
    fun i p q => a.clean i (by omega) q,a.stop⟩

theorem identity (b : Sight f good x₁ len' pitch g' r₁)
    (long : max x x₁ + j.q + pitch.q ≤ min r r₁) :
    j=pitch ∧ g=g' ∧ r=r₁ := by
  have eq : g=g' := fine_wilf (l:=max x x₁) (r:=min r r₁)
    j.pos pitch.pos a.least.2.1 b.least.2.1 (by omega)
    (fun i u v => (a.word i (by omega) (by omega)).symm.trans
      (b.word i (by omega) (by omega)))
  have h := Least.unique (a:=a.least) (b:=b.least) eq
  have : j=pitch := by cases j;cases pitch;simp_all
  refine ⟨this,eq,?_⟩
  have := j.pos;have := pitch.pos
  subst g'
  have c : r₁≤r := Int.le_of_not_gt (fun d =>
    a.stop (b.clean _ (by omega) d) (b.word _ (by omega) d))
  exact Int.le_antisymm (Int.le_of_not_gt (fun d =>
    b.stop (a.clean _ (by omega) d) (a.word _ (by omega) d))) c

end Sight

/-- Mathematical point and the heading seen by each ordinary physical right. -/
def look (f : High.Line A) (good : Int → Prop) (x z : Int)
    (j : Pitch π) (g : High.Line A) (r : Int) :=
  Sight f good (x+z+W.reach) (5*W.Ys) j g r

def scopeAt (f : High.Line A) (good : Int → Prop) (c₀ : Int)
    (j : Pitch π) (g : High.Line A) (r : Int) :=
  Sight f good (c₀+S.F.N+W.reach) (3*W.Ys) j g r

theorem look.scopeAt {W : Circuit L C₀ N}
    (a : W.look f good x z j g r) (digit : Digit S.F.N z)
    (b : Digit S.F.N u) (cut : c₀=x+u) :
    W.scopeAt f good c₀ j g r := by
  have := digit.1;have := digit.2;have := b.1;have := b.2
  have := W.wide;have := W.high
  have := a.long
  exact a.atNext (by omega) (by omega)

theorem scopeAt.common {W : Circuit L C₀ N}
    (a : W.scopeAt f good c₀ j g r)
    (b : W.scopeAt f good c₁ pitch g' r₁)
    (lo : c₀<c₁+S.F.N) (hi : c₁<c₀+S.F.N) :
    j=pitch ∧ g=g' ∧ r=r₁ := by
  have := j.size;have := pitch.size;have := W.wide;have := W.high
  have := a.long;have := b.long
  exact a.identity b (by omega)

end Circuit
end
end GSH.Terminal

