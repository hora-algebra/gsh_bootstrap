module

public import GSH.Shelter.Harbor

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

def age (j : Pitch π) (left c₀ : Int) := (c₀-left)/j.q
def rem (j : Pitch π) (left m c₀ : Int) := m-age j left c₀

namespace Harbor
variable {W} (u : W.Harbor f good x j g ℓ r left m)
include u

theorem bounds (h : W.Local) (lo : ℓ≤c₀) (hi : c₀≤x+S.F.N) :
    -1≤age j left c₀ ∧ age j left c₀≤π.Z := by
  have := u.position;have := u.close;have := W.high;have := h.large
  have pos := j.pos;have := j.size
  have mul := Int.mul_le_mul_of_nonneg_left (show 1≤j.q from pos) (show 0≤π.Z by omega)
  rw [Int.mul_one] at mul
  constructor
  · rw [age,Int.le_ediv_iff_mul_le pos,Int.neg_one_mul]
    omega
  · apply Int.le_of_lt_add_one
    rw [age,Int.ediv_lt_iff_lt_mul pos,Int.add_mul,Int.one_mul]
    omega

omit u in theorem sum : rem j left m c₀= -((c₀-(left+j.q*m))/j.q) := by
  have e : c₀-(left+j.q*m)=c₀-left+(-m)*j.q := by
    rw [Int.neg_mul,Int.mul_comm m j.q];omega
  rw [e,Int.add_mul_ediv_right _ _ (Int.ne_of_gt j.pos),rem,age]
  omega

theorem tailAge (h : W.Local) (lo : ℓ≤c₀) (hi : c₀≤x+S.F.N) :
    0≤rem j left m c₀ ∧ rem j left m c₀≤1500*N.s.base := by
  have pos := j.pos;have := u.finish.2;have := u.space
  have := W.high;have := W.wide;have := j.size
  constructor
  · rw [sum]
    have e : (c₀-(left+j.q*m))/j.q<1 := by
      rw [Int.ediv_lt_iff_lt_mul pos,Int.one_mul];omega
    omega
  · have := u.bounds h lo hi
    have s := N.s.basePos
    have b := (N.s.bounds m).2
    have := Int.mul_le_mul_of_nonneg_right (show N.s.theta m+2≤1001 by have := u.short;omega)
      (Int.le_of_lt s)
    unfold rem
    omega

theorem comparison (h : W.Local)
    (cut : x≤c₀ ∧ c₀≤x+S.F.N) (pivot : x≤c₁ ∧ c₁≤x+S.F.N) :
    let k := rem j left m c₀-(r-c₁)/j.q;
    -π.Z≤k ∧ k≤π.Z := by
  dsimp only
  have a := u.finish.1;have b := u.finish.2
  have := W.high;have := j.pos;have := j.size
  have e := Int.mul_ediv_add_emod (c₀-left) j.q
  have w := Int.mul_ediv_add_emod (r-c₁) j.q
  have y := Ordinary.rem j.pos (c₀-left)
  have q := Ordinary.rem j.pos (r-c₁)
  have m := Int.mul_le_mul_of_nonneg_left (show 1≤j.q from j.pos)
    (show 0≤π.Z by have := h.large;omega)
  rw [Int.mul_one] at m
  have := h.spare;have := W.wide
  unfold Digit at y q
  apply And.intro
  · apply Int.le_of_mul_le_mul_left _ j.pos
    rw [rem,age,Int.mul_sub,Int.mul_sub,Int.mul_neg,Int.mul_comm j.q π.Z]
    omega
  · apply Int.le_of_mul_le_mul_left _ j.pos
    rw [rem,age,Int.mul_sub,Int.mul_sub,Int.mul_comm j.q π.Z]
    omega

end Harbor
end Circuit
end
end GSH.Terminal

