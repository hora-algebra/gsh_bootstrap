module

public import GSH.Startup.Window
public import GSH.Mixed.Geom.SightScope
public import GSH.Greeting.Current

@[expose] public section

/-! Extraction of the actual observations required by the terminal
priority tests. The phase field is at the departure, not the site. -/
set_option autoImplicit false
namespace GSH.Startup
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
open GSH.Survey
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
  {β x₁ x₂ : Int} {h : High.Line A} {family : High.Family K.n}


structure Range (F : Almanac T R s C L Y) (B : Circuit γ C₀ N) : Prop extends Fits F B where
  headroom : 4*S.F.N+B.reach≤F.P.B
  step : 1000*B.Ys<B.step
  interval : B.reach+S.F.N≤π.d
  sizes : B.Local

def Spins (F : Almanac T R s C L Y) (B : Circuit γ C₀ N) (t : Tape A M Y g.d)
    (i : Nat) (e : Int) :=
  ∀ x : Int, i-S.F.N≤x → x≤i+S.F.N+B.reach →
    F.grid t (x+e*B.step)=(F.grid t x).move (e*B.step)

theorem still (F : Almanac T R s C L Y) (B : Circuit γ C₀ N) (t : Tape A M Y g.d) (i : Nat) :
    Spins F B t i 0 := by
  intro x _ _
  simp [Tile.move]

namespace Finding
variable (a₁ : Finding F B t i r q f c)
include a₁

theorem shared : Circuit.Shared π.d (reply F B t i r c)
    (Circuit.scene (line R.letter (letters t)) f a₁.tone.q r) :=
  ⟨(a₁.timed (ρ:=a₁.tone) rfl).1,a₁.period,a₁.read⟩

theorem begins (u : (reply F B t i r c).extra=true) :
    Same (i+Circuit.threshold S) r (line R.letter (letters t)) f ∧
      (∀ a, i+Circuit.threshold S≤a → a<r → plainAt T R t a) := by
  have e := (a₁.gate.mp u).2.1
  have y : (i+Circuit.threshold S:Int)=((i+Periods.onset S:Nat):Int) := by
    have := S.width_bounds
    unfold Circuit.threshold Periods.onset
    omega
  rw [y]
  exact ⟨fun _ a b => (word_at e a b).1,fun _ a b => (word_at e a b).2⟩

theorem inquiry (inner : a₁.tone.q≤γ.Q → (reply F B t i r c).extra=true → (S.F.info h₀).1≠.outer) :
    B.Inquiry (reply F B t i r c) (line R.letter (letters t)) (plainAt T R t)
      a₁.tone f i (F.zeta t i) r h₀ :=
  ⟨a₁.look,a₁.timed rfl,a₁.shared,inner,fun h _ => a₁.begins h⟩

theorem sweep (size : Range F B) (move : Spins F B t i e) :
    B.Sweep (reply F B t i r c) (F.grid t) F.P.B i (F.zeta t i) r e := by
  refine ⟨a₁.vantage size.headroom,size.step,size.interval,?_,move,
    fun b x v => a₁.east b v.1 v.2⟩
  intro live
  rw [scalar]
  exact (a₁.later.mp live).2

end Finding

end
end GSH.Startup
