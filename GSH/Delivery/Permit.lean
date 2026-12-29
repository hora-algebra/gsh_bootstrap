module

public import GSH.Delivery.Edges

@[expose] public section

/-! A successful family test on the original word supplies exactly
the phase test used by the high dispatcher, at every later cut
inside the chosen periodic run. -/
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

theorem clean_section (fit : Fits F B)
    (sight : Circuit.Sight (line R.letter (letters t)) (plainAt T R t) x z₁ ρ f r)
    (eq : ρ.q=q) (l : x≤k) (h : j≤r) :
    CleanRun T R t k j q f := by
  refine ⟨by rw [←eq];exact sight.least,by have := fit.scale;have := ρ.size;omega,?_⟩
  intro b lo hi
  have v := (sight.clean b (by omega) (by omega)).2
  rw [Int.toNat_natCast] at v
  exact Prod.ext ((signal_label T _ _ _).trans (sight.word b (by omega) (by omega))) v

theorem authorized (fit : Fits F B)
    (harbor : B.Harbor (line R.letter (letters t)) (plainAt T R t)
      i ρ f y r ℓ₀ m₀)
    (shape : S.Shape (fromGap R.letter t i) top₀ family)
    (cover : Circuit.covers S family i y)
    (inner : Circuit.Inner S family (line R.letter (letters t)) f i)
    (eq : ρ.q=q) (before : j≤r) :
    Periods.Permit S t R i j q f := by
  refine ⟨clean_section fit harbor.spell eq ?_ before,(Startup.criterion shape).mpr inner⟩
  have := cover.1
  unfold Periods.onset
  unfold Circuit.threshold at *
  omega

theorem shared (west : Portage F P₀ w w' o' t u i a j)
    (pure : Plain F S u i j) : HighPair.Common T R t u i j :=
  ⟨fun z l b => west.word z (by omega) b,fun _ l b => west.clear _ l (by omega),
    fun _ l b => pure.free _ l (by omega)⟩

theorem common_slice (west : Portage F P₀ w w' o' t u i a j) :
    High.cut (fromGap R.letter t i) 0 (j-i:Int)=
      High.cut (fromGap R.letter u i) 0 (j-i:Int) := by
  have a₁ := west.slice
  rwa [west.coord] at a₁

theorem fixed_equipped (west : Portage F P₀ w w' o' t u i a j)
    (pure : Plain F S u i j) (origin₀ : Boundary.Key W w a)
    (offer : Fixed C₀ R t i j h₀) : Equipped F B C₁ P₀ w' a i j u h₀ :=
  .inl ⟨transferKey origin₀ west.prefixRaw,offer.carried (shared west pure) (common_slice west)⟩
end
end GSH.Delivery
