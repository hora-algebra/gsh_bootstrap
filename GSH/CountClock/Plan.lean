module

public import GSH.CountClock.Multiples

@[expose] public section

/-!
The projected low primary has left datum D and right datum E.
The projection vcode is the advertised bottom residue of the
right arm, included inside E. H carries the complete angular
name, the period and the fixed offset of a positive shift.
No decoding properties of the finite alphabets are needed.
-/
set_option autoImplicit false
namespace GSH.CountClock
noncomputable section
open Classical Counter
variable {D E H X U : Type} {c : Nat}
    {n m u v w x y z q a b ξ η : Int}


abbrev Group := Fin 8
abbrev Color := Fin 1000
abbrev Name (D E H : Type) := (D × E) ⊕ H
abbrev Label (D E : Type) := Compare.Letter D E Group

structure Plan (E H X : Type) extends Tune H where
  tag : H → X
  plain : X → Bool
  exposure : X → Group × Bool
  informed : X → Group × Color
  pitch : H → Int
  offset : H → Int
  vcode : E → Int
  trim : E → Nat

namespace Plan
variable (p : Plan E H X)

def exposed (h : H) := (p.exposure (p.tag h)).1
def tinted (h : H) := (p.exposure (p.tag h)).2
def center (h : H) := if p.tinted h then p.bottom.T/2 else p.bottom.T/4
def label : Name D E H → Label D E
| .inl b => .inl b
| .inr h => .inr (p.exposed h)

def passive : Name D E H → Bool
| .inl _ => false
| .inr h => p.plain (p.tag h)

def stage (v : Name D E H) : Fin 2 := if p.passive v then 1 else 0
def neutral : Name D E H → Int
| .inl _ => 100
| .inr _ => 0

def origin : Name D E H → Option X
| .inl _ => none
| .inr h => some (p.tag h)

def legal (h : H) :=
  0<p.pitch h ∧ p.pitch h≤p.d ∧ -p.Z≤p.offset h ∧ p.offset h≤p.Z

def priority (h : H) (ξ : Int) :=
  p.legal h ∧ p.Z<ξ ∧ ξ<p.W-p.Z ∧ p.bottom.long h ξ ∧
    Mix.Carry.Close p.bottom.T ξ (p.center h) (p.bottom.T/1000)

def requirements (v : Name D E H) (n ξ : Int) :=
  Seed (p.passive v) p.W n ξ ∧
  match v with
  | .inl (_,e) =>
    ξ%p.bottom.T=0 ∧ (n%p.W-ξ)%p.bottom.codeMod=0 ∧
      (n%p.W-ξ)%p.bottom.T=p.vcode e
  | .inr h => p.priority h ξ ∧ p.Y<(n%p.W-ξ)%p.bottom.T

def demand (v : Name D E H) (k : Mode) (n ξ : Int) :=
  p.requirements v n ξ ∧ (k≠.ordinary → p.passive v=true)

theorem lowStage (d : D) (e : E) : p.stage (.inl (d,e))=0 := rfl
theorem stageEq (v : Name D E H) : p.stage v=0 ↔ p.passive v=false := by
  unfold stage
  cases p.passive v <;> decide

theorem seed_valid {v : Name D E H} (k : Mode) (h : p.demand v k n ξ) :
    Seed (p.passive v) p.W n ξ := h.1.1

def adjust (h : H) (ξ : Int) :=
  -(p.slope (p.pitch h)*(p.pitch h*(ξ-p.W)+p.offset h))

theorem adjusted {h : H} (m : p.priority h ξ) : Digit p.height (p.adjust h ξ) := by
  obtain ⟨⟨lo,hi,u,v⟩,l,r,_⟩ := m
  obtain ⟨a,b,_⟩ := placement_mask lo u v l r
  have e := p.slope_eq lo hi
  have t := p.slope_pos lo hi
  have z := Int.mul_lt_mul_of_pos_left a t
  have w := Int.mul_neg_of_pos_of_neg t b
  rw [Int.mul_neg,Int.mul_comm _ (p.pitch h*p.W),←e] at z
  unfold liftL at z w
  unfold Digit adjust
  simp only [↓reduceIte] at z w
  omega

end Plan
end
end GSH.CountClock

