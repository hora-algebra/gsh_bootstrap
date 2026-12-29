module

public import GSH.Follow.Predecessor

@[expose] public section

set_option autoImplicit false
namespace GSH.Follow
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

open Boundary GSH.Sites Rejoin Assimilation
variable {B₂ : Basis A M Y g.d} {rad cap₀ : Nat} {stride : Int}
variable {U' : Panel W w' T u} {Z₀ : Panel W w T t} {Z₁ : Panel W w' T u}

theorem can_enter (old : Z₀.Actual o) (order : Z₀.run.Before U.run)
    (date : Z₀.date=U.prior.out) (act : U'.Actual o')
    (same : TwinSuffix T W w w' a b o o' t u)
    (twin : TwinPanel U U' a b) (strictly : a<Z₀.run.lo) :
    U.prior.out+b≤U'.prior.out+a := by
  obtain ⟨Z₁,new,match₁⟩ := same.panels old strictly
  have order₁ : Z₁.run.Before U'.run := by
    have := match₁.firm.pair.left
    have := twin.firm.pair.left
    unfold Run.Before at *
    omega
  have := earlier act new order₁
  have := match₁.date
  omega

theorem trim (twin : TwinPanel U U' a b)
    (early : U.run.start R<U.prior.out → U.prior.out+b≤U'.prior.out+a) :
    U.start+W.coord w' b≤U'.start+W.coord w a := by
  have v : U.prior.out≤U.run.pos R (U'.run.entry R U'.prior) := by
    by_cases lt : U.run.start R<U.prior.out
    · have := early lt
      have x : U'.prior.out≤U'.run.pos R (U'.run.entry R U'.prior) := U'.ok.early.1
      have := twin.firm.pos (U'.run.entry R U'.prior)
      omega
    exact Nat.le_trans (Nat.le_of_not_gt lt) (U.run.pos_start R _)
  have first : U.first≤U.run.pos R (U'.run.entry R U'.prior) := U.ok.run.input_le v
  have eq : U.run.pos R (U'.run.entry R U'.prior)+b=U'.first+a := twin.firm.pos _
  have := U.enter; have := U'.enter
  have := twin.firm.start
  have e := twin.left
  unfold Panel.nominalStart at e
  omega

theorem start_bound (ok : WellFormed L t) (act : U.Actual o) (act' : U'.Actual o')
    (same : TwinSuffix T W w w' a b o o' t u) (twin : TwinPanel U U' a b)
    (site : (F.line t).site i) (live : i<F.stop t)
    (late : W.coord w a+s.δ+200*s.R≤i) (reach : i≤U.start) :
    U.start+W.coord w' b≤U'.start+W.coord w a := by
  apply trim twin
  intro lt
  obtain ⟨Z,old,order,date,close⟩ := predecessor act lt
  exact can_enter old order date act' same twin (strict ok old site live late (by omega))

end
end GSH.Follow
