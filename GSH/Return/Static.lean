module

public import GSH.Return.Grade

@[expose] public section

/-! Equal unshifted tags at a physical high seam. -/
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

theorem transferKey (k : Boundary.Key W w a) (part : Fragment R w w' 0 a) :
    Boundary.Key W w' a := by
  obtain ⟨s,i,e,ok,l,r⟩ := k
  exact ⟨s,i,e,part.key ok (by omega),l,r⟩

theorem staticReturn (laws : Laws T) (atLast : AtLast F) (fin : F.Final)
    (size : Stage F B W) (room : S.F.N≤slack)
    (past : TwinSuffix T W w w' b b' o o' t u)
    (high : HighOrigin P₀ w o (F.actual t ha) n a b n₂ i)
    (high' : HighOrigin P₀ w' o' (F.actual u hb) n' a' b' n₁ i')
    (pure : Plain F S t i j) (pure' : Plain F S u i' j')
    (env : Environment F B table ν W t i j w b o)
    (env' : Environment F B table ν W u i' j' w' b' o')
    (k : Boundary.Key W w a) (k' : Boundary.Key W w' a')
    (dest : Circuit.Receiver S (F.grid t) j h₀ y)
    (dest' : Circuit.Receiver S (F.grid u) j' h₀ y)
    (bid : StaticBid F B table ν t i j h₀ y)
    (left : Fixed C₀ R u i' j' h₀) :
    Verdict F S (desk F B table ν) t u i i' j j' slack (S.read h₀) := by
  have f := level size.toFits pure.active bid.fixed.flat.left dest
  have f' := level size.toFits pure'.active left.flat.left dest'
  have := S.F.right dest.1
  refine verified (f'.base size.width) pure'.active (by omega) (by omega)
    (bid.settled laws size high.fit env env' ?_ ?_ left)
  · have a := env.seam;have b := env'.seam;subst j;subst j'
    exact Boundary.unshifted laws atLast fin past high high' pure pure' k k'
      (S.F.left f.left).2.1 f.sum (S.F.left f'.left).2.1 f'.sum
  rw [←env.seam,←env'.seam]
  have live : j≤F.stop t :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) pure.stop) (Nat.le_of_lt pure.active.2.2.2.1)
  exact Boundary.close atLast fin past high high' (by rwa [env.seam])
    (fun z => iff_of_false (k.clear z) (k'.clear z))

end
end GSH.Return
