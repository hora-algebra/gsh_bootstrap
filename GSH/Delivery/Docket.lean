module

public import GSH.Delivery.Accepted

@[expose] public section

/-! Record the optional finite field supplied at the lower clock.
On a static high there is no counter arm to carry it. -/
set_option autoImplicit false
namespace GSH.Delivery
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j q r k z n : Nat} {F : Almanac T R s C L Y}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P} {t u : Tape A M Y g.d}
    {x y e : Int}
variable {b a : Nat}
open GSH.Survey GSH.Startup
variable {area : Nat} {W : Control R} {w : Word A} {o : Run A → Prior → Y}
    {U : Panel W w T t}
open Dispatch Terminal
variable {J I Z : Type} {a₀ : Beacon.Tables p} {l₀ c₀ : Nat}
    {D : Beacon.Ports a₀ l₀} {γ : Orbit.Lamp A}
    {C₀ : Necklaces.Equipment S D γ.Q} {π : CountClock.Plan J H S.tag}
    {N : CountClock.Machine π I Z c₀} {B : Circuit γ C₀ N} {ρ : CountClock.Pitch π}
    {j₀ u₀ : Int} {E₀ : Terminal.Early γ C₀}
variable {ν : Int} {f : High.Line A} {table : Y → Intervals.Table s S}
variable {c : Sample A M Y s g} {v : Terminal.Survey A}
open Mix.Tiles
open High Mix.Period
variable {C₁ : Wiring.Harness C₀ π} {h₀ h₁ : S.tag} {opt : Option S.tag}
  {β x₁ x₂ : Int} {family : High.Family K.n}

variable {b₀ n₂ : Nat} {ha : WellFormed L t} {P₀ : Pins W}
    {ι : Type}

variable {d₁ i' j' q' r' n' a' b' n₁ k₁ k₂ : Nat}
  {w' : Word A} {o' : Run A → Prior → Y} {hb : WellFormed L u}
  {v' : Terminal.Survey A} {c' : Sample A M Y s g}
  {f' : High.Line A} {x' y' z₁ z₂ β' : Int}
variable {e' : Int} {α α' : Int}


variable {G : Board K H Y g.d} {φ : H → H} {goal : Call p M V}

open Assimilation
variable {veto : Int → Prop} {key key' : P.J}
variable {mc mc' : Int}


open Rejoin Terminal.Circuit Wiring CountClock
variable {ℓ₀ ℓ₁ tail₀ tail₁ pad₀ pad₁ m₀ m₁ : Int} {v₀ v₁ v₂ : N.Arm} {a₂ a₃ a₄ : H}

open Necklaces
variable {G₀ : Run A} {later₀ : Int} {θ : Nat}

variable {σ : Pitch π} {ω : Int}
open Departing Boundary
variable {m p₁ x₀ k₀ : Nat}

variable {slack x₃ k₃ : Nat}
open GSH.Sites
variable {role : Physical.Role K.n} {display : Int → Prop}
open PowerTrials
open Rightward HighPair
open GSH.Return GSH.Across
variable {window origin target costs : Nat} {assign : S.tag → Int → Int → Z}
   {slot : Fin l₀} {name : Dispatch.Call p M V} {seat : Seated W F B}
   {top₀ : Int} {w'' : Word A}


def SentAs (F : Almanac T R s C L Y) (B : Circuit γ C₀ N) (C₁ : Harness C₀ π)
    (P₀ : Pins W) (w : Word A) (a i j : Nat) (t : Tape A M Y g.d) (h₀ : S.tag) (val : Z) :=
  (Boundary.Key W w a ∧ Fixed C₀ R t i j h₀) ∨
    ∃ ρ q f β e α ℓ₀ a₂ v₀ G₀ key,
      Departing.Shift F B C₁ t i j ρ q f h₀ β e α ℓ₀ a₂ v₀ ∧
      P₀.lamp.clean (line R.letter w) a ∧ Shifted P₀ w a G₀ ∧
      ℓ₀+a=j+(G₀.start R:Int) ∧ (G₀.lo:Int)+j≤i+(a:Int)+Periods.cutoff S ∧
      West (S.X.atKey key) S.B h₀ β (j-i:Int) (S.F.lev K.n).L
        (High.cut (fromGap R.letter t i) 0 (j-i:Int)) ∧
      (N.data v₀.tag).extras=val

def MovingAs (F : Almanac T R s C L Y) (B : Circuit γ C₀ N) (C₁ : Harness C₀ π)
    (P₀ : Pins W) (w : Word A) (o : Run A → Prior → Y) (a b i j : Nat)
    (t : Tape A M Y g.d) (h₀ : S.tag) (y : Int) (val : Z) :=
  ∃ ρ r q f c β e α ℓ₀ a₂ v₀ U a₄ v₂ key veto,
    WithPanel F B C₁ t i j ρ r q f c h₀ β e α ℓ₀ a₂ v₀ w o P₀ a b U ∧
    Raised T R B C₁ t j h₀ ρ f r a₄ v₂ ∧
    (π.plain h₀=true ∨ v₀.tag=v₂.tag) ∧ Circuit.authorizes C₀ π h₀ ∧
    S.Far key veto (Sheet F B t i) (line R.letter (letters t)) i
      (F.zeta t i) (S.F.lev K.n).L .positive h₀ β (j-i:Int) y ∧
    (N.data v₀.tag).extras=val

structure ReceiptAs (F : Almanac T R s C L Y) (B : Circuit γ C₀ N) (C₁ : Harness C₀ π)
    (table : Y → Intervals.Table s S) (ν : Int)
    (P₀ : Pins W) (w : Word A) (o : Run A → Prior → Y) (a b i j : Nat)
    (t : Tape A M Y g.d) (h₀ : S.tag) (y : Int) (val : Z) : Prop where
  dest : Rightward.End F B C₁ t j h₀ y
  bid : (Boundary.Key W w a ∧ StaticBid F B table ν t i j h₀ y) ∨
    MovingAs F B C₁ P₀ w o a b i j t h₀ y val


theorem ReceiptAs.erase {val : Z}
    (h : ReceiptAs F B C₁ table ν P₀ w o a b i j t h₀ y val) :
    Receipt F B C₁ table ν P₀ w o a b i j t h₀ y := by
  refine ⟨h.dest,Or.imp_right ?_ h.bid⟩
  rintro ⟨ρ,r,q,f,c,β,e,α,ℓ₀,a₂,v₀,U,a₄,v₂,key,veto,one,stamp,safe,auth,bid,_⟩
  exact ⟨ρ,r,q,f,c,β,e,α,ℓ₀,a₂,v₀,U,a₄,v₂,key,veto,one,stamp,safe,auth,bid⟩

end
end GSH.Delivery
