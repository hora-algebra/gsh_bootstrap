module

public import GSH.Shelter.Age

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

def Spent (_W : Circuit L C₀ N) (x r m : Int) :=
  m<30*N.s.C ∨ N.backup m ∨ ∃ c₀,
    x≤c₀ ∧ c₀≤x+S.F.N ∧ N.banOrd ((r-c₀)/j.q)

def Brief (N : CountClock.Machine π I Y c) (v : Int) :=
  (CountClock.Machine.Receiver.short (M:=N) v).valid ∨
    (CountClock.Machine.Receiver.extra (M:=N) v).valid

namespace Harbor
variable {W} (u : W.Harbor f good x j g ℓ r left m)
include u

theorem spare (h : W.Local) (loss : W.Spent (j:=j) x r m)
    (lo : ℓ≤c₀) (hi : c₀≤x+S.F.N) :
    (CountClock.Machine.Sender.short (M:=N) (age j left c₀)).valid ∧
    Brief N (rem j left m c₀) := by
  have b := u.bounds h lo hi
  have s := u.tailAge h lo hi
  refine ⟨b,?_⟩
  rcases loss with a | a | ⟨c₁,x₁,x₂,a⟩
  · left
    exact ⟨s.1,by have := N.s.cp;unfold rem;omega⟩
  · right
    exact CountClock.Machine.backup_extra a (by
      unfold rem
      have := h.spare;have := W.wide;have := j.pos;have := j.size;constructor <;> omega) s.1 s.2
  · right
    exact CountClock.Machine.ordinary_loss a
      (u.comparison h ⟨Int.le_trans u.onset.1 lo,hi⟩ ⟨x₁,x₂⟩) s.1 s.2

theorem huge (a : ℓ+j.q*(40*N.s.C)≤r) : 30*N.s.C≤m := by
  have := Int.mul_pos j.pos N.s.cp
  have s := Int.mul_le_mul_of_nonneg_right (show 1≤N.s.C from N.s.cp) (Int.le_of_lt j.pos)
  rw [Int.one_mul,Int.mul_comm N.s.C j.q] at s
  have e (t : Int) : j.q*(t*N.s.C)=t*(j.q*N.s.C) := by
    rw [Int.mul_left_comm]
  have := u.position;have := u.finish.2;have := j.pos
  apply Int.le_of_mul_le_mul_left _ j.pos
  rw [e] at a ⊢
  omega

end Harbor
end Circuit
end
end GSH.Terminal

