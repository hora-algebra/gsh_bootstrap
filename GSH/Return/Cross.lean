module

public import GSH.Return.Static

@[expose] public section

/-! The two physical witnesses to be combined on a high agreement.
The left-hand witness uses no data from the donor's prefix. -/
set_option autoImplicit false
namespace GSH.Return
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
open GSH.Across

structure Scheme (F : Almanac T R s C L Y) (B : Circuit γ C₀ N)
    (W : Control R) (slack : Nat) : Prop where
  laws : Laws T
  atLast : AtLast F
  fin : F.Final
  size : Stage F B W
  ctrl : Counted W N
  sc : Counter.Fits N.s g
  room : S.F.N+B.reach≤slack
  grid : F.P.program.S∣B.step
  limit : γ.Q≤W.Q₀

structure Encounter (F : Almanac T R s C L Y) (B : Circuit γ C₀ N)
    (table : Y → Intervals.Table s S) (ν : Int) (P₀ : Pins W)
    (w : Word A) (o : Run A → Prior → Y) (a b i j : Nat) (t : Tape A M Y g.d) : Prop where
  env : Environment F B table ν W t i j w b o
  pure : Plain F S t i j
  present : ∃ n n₂, HighOrigin P₀ w o (F.actual t pure.active.1) n a b n₂ i

def Equipped (F : Almanac T R s C L Y) (B : Circuit γ C₀ N) (C₁ : Harness C₀ π)
    (P₀ : Pins W) (w : Word A) (a i j : Nat) (t : Tape A M Y g.d) (h₀ : S.tag) :=
  (Boundary.Key W w a ∧ Fixed C₀ R t i j h₀) ∨
    ∃ ρ q f β e α ℓ₀ a₂ v₀ G₀ key,
      Departing.Shift F B C₁ t i j ρ q f h₀ β e α ℓ₀ a₂ v₀ ∧
      P₀.lamp.clean (line R.letter w) a ∧ Shifted P₀ w a G₀ ∧
      ℓ₀+a=j+(G₀.start R:Int) ∧ (G₀.lo:Int)+j≤i+(a:Int)+Periods.cutoff S ∧
      West (S.X.atKey key) S.B h₀ β (j-i:Int) (S.F.lev K.n).L
        (High.cut (fromGap R.letter t i) 0 (j-i:Int))

def Moving (F : Almanac T R s C L Y) (B : Circuit γ C₀ N) (C₁ : Harness C₀ π)
    (P₀ : Pins W) (w : Word A) (o : Run A → Prior → Y) (a b i j : Nat)
    (t : Tape A M Y g.d) (h₀ : S.tag) (y : Int) :=
  ∃ ρ r q f c β e α ℓ₀ a₂ v₀ U a₄ v₂ key veto,
    WithPanel F B C₁ t i j ρ r q f c h₀ β e α ℓ₀ a₂ v₀ w o P₀ a b U ∧
    Raised T R B C₁ t j h₀ ρ f r a₄ v₂ ∧
    (π.plain h₀=true ∨ v₀.tag=v₂.tag) ∧ Circuit.authorizes C₀ π h₀ ∧
    S.Far key veto (Sheet F B t i) (line R.letter (letters t)) i
      (F.zeta t i) (S.F.lev K.n).L .positive h₀ β (j-i:Int) y

structure Receipt (F : Almanac T R s C L Y) (B : Circuit γ C₀ N) (C₁ : Harness C₀ π)
    (table : Y → Intervals.Table s S) (ν : Int)
    (P₀ : Pins W) (w : Word A) (o : Run A → Prior → Y) (a b i j : Nat)
    (t : Tape A M Y g.d) (h₀ : S.tag) (y : Int) : Prop where
  dest : Rightward.End F B C₁ t j h₀ y
  bid : (Boundary.Key W w a ∧ StaticBid F B table ν t i j h₀ y) ∨
    Moving F B C₁ P₀ w o a b i j t h₀ y

theorem Scheme.side (z : Scheme F B W slack) : S.F.N≤slack := by
  have := z.room;have := z.size.reach;omega

theorem Encounter.limited (z : Encounter F B table ν P₀ w o a b i j t) (fit : Fits F B) :
    Rightward.Limited T R B t j :=
  Rightward.limited fit z.env.lit z.env.seam.symm

theorem Encounter.sides (d : Encounter F B table ν P₀ w o a b i j t)
    (h : Encounter F B table ν P₀ w' o' a' b' i' j' u)
    (z : Scheme F B W slack) (past : TwinSuffix T W w w' b b' o o' t u) :
    Rightward.Window F B t u j j' := by
  have live : j≤F.stop t :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) d.pure.stop)
      (Nat.le_of_lt d.pure.active.2.2.2.1)
  obtain ⟨n,n₂,high⟩ := d.present
  have e := d.env.seam; have v := h.env.seam
  subst j;subst j'
  exact Rightward.suffix z.size
    (from_twin z.atLast z.fin d.pure.active.1 h.pure.active.1 high.fit live past)
    (firstLetter (twin z.laws past)) (unmarked d.pure) (unmarked h.pure)

end
end GSH.Return
