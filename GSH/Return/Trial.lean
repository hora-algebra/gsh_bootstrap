module

public import GSH.Return.Related

@[expose] public section

/-! The physical trial on the right may be interpreted on its
chosen continuation. Only the used prefixes of its answer table
enter the assertion, even in the ordinary case. -/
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
namespace Related
variable (h : Related F B t u i j)
include h

theorem width : (S.F.lev K.n).M<S.F.N := by
  have := h.fit.width
  have := S.width_bounds;have := S.F.ap
  unfold Station.width at *
  omega

theorem shape (known : S.Shape (fromGap R.letter t i) z₁ family) :
    S.Shape (fromGap R.letter u i) z₁ family := by
  have eq (k : Nat) (small : k≤K.n) :
      High.track S.G.Z (fromGap R.letter t i) z₁ k=
        High.track S.G.Z (fromGap R.letter u i) z₁ k := by
    apply High.prefix_eq (spec _ _ _) (spec _ _ _) (Nat.le_refl K.n) _ (.inl rfl) small
    intro z lo hi
    change z<(S.F.lev K.n).M at hi
    have := h.start;have := S.F.toFrame.positive;have := h.width
    exact h.words z lo (by omega)
  have := family.h.isLt
  refine ⟨fun i' l => ?_,fun e i' l => ?_,fun e => ?_⟩
  · rw [←eq _ (by omega)]
    exact known.previous _ l
  · rw [←eq _ (by omega)]
    exact known.all e _ l
  rw [←eq _ (by omega)]
  exact known.large e

theorem tail : Same 0 (30*S.F.N) (shift (fromGap R.letter u i) (j-i:Int))
    (shift (fromGap R.letter t i) (j-i:Int)) := by
  intro z lo hi
  have := h.start
  exact (h.words ((j-i:Int)+z) (by omega) (by omega)).symm

theorem cutEq : High.cut (fromGap R.letter t i) 0 (j-i:Int)=
    High.cut (fromGap R.letter u i) 0 (j-i:Int) :=
  cut_same (fun z a b => h.words z a (by have := S.F.toFrame.positive;omega))

theorem standard
    (bid : S.Real ((desk F B table ν).calls t i) goal (fromGap R.letter t i)
      (F.zeta t i) family veto (Sheet F B t i) h₀ (j-i:Int) y) :
    S.Real ((desk F B table ν).calls u i) goal (fromGap R.letter u i)
      (F.zeta u i) family veto (Sheet F B u i) h₀ (j-i:Int) y := by
  rw [←h.calls,←h.zeta,←h.sheet]
  obtain ⟨name,kind,clear,old,tests,left,sum,flag,dst⟩ := bid
  refine ⟨name,kind,clear,h.shape old,tests,by rw [←h.cutEq];exact left,sum,flag,?_⟩
  intro g a
  obtain ⟨right,rest⟩ := dst g (fun z l m => (h.tail _ l m).symm.trans (a z l m))
  refine ⟨right,?_⟩
  intro r lo hi ans check
  have := h.width;have := h.start;have := S.F.toFrame.positive
  have e : (S.F.lev K.n).M≤(j-i:Int)+r := by omega
  have a : Same 0 ((j-i:Int)+r) (fromGap R.letter t i) (fromGap R.letter u i) :=
    fun z a b => h.words _ a (by omega)
  have b := rest _ lo hi ans check
  rw [Station.result,S.G.out_visible _ e a] at b
  exact b

theorem far
    (bid : S.Far key veto (Sheet F B t i) (line R.letter (letters t))
      i (F.zeta t i) mc role h₀ β (j-i:Int) y) :
    S.Far key veto (Sheet F B u i) (line R.letter (letters u))
      i (F.zeta u i) mc role h₀ β (j-i:Int) y := by
  rw [←h.zeta,←h.sheet]
  refine ⟨bid.name,bid.kind,bid.clear,bid.sum,bid.forced,bid.checks,?_,?_⟩
  · change West _ _ _ _ _ _ (High.cut (fromGap R.letter u i) 0 (j-i:Int))
    rw [←h.cutEq]
    exact bid.west
  exact fun _ a => bid.east _ (fun z l m => (h.tail _ l m).symm.trans (a z l m))

end Related
end
end GSH.Return
