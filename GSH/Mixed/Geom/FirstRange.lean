module

public import GSH.Meetings.Future
public import GSH.Relocation.Shortened

@[expose] public section

set_option autoImplicit false
namespace GSH.Relocation
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j q r k z n : Nat} {F : Almanac T R s C L Y}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P} {t u : Tape A M Y g.d}
    {x y : Int}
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



variable {v v' : Tape A M Y g.d}
    {x₀ x₁ n₀ m₀ n₁' m₁ n₃ m₃ p₃ a₃ k₃ j₃ q₃ j₄ fore aft fore' aft' : Nat}
    {G : Board K H Y g.d} 


theorem highBefore (fit : Fits F B) (wf : WellFormed L t)
    (site : (F.line t).site i) (last : (F.line t).next i < (F.line t).bound) :
    F.highOK S t i := by
  have := F.space.facts;have := F.space.large
  have := S.F.level (Nat.le_refl K.n)
  have := fit.width
  have := (F.measured t wf).steps_long site last
  have := (F.line t).next_adv i
  refine ⟨wf,⟨by omega,site⟩,?_,last,rfl⟩
  unfold Station.widthAt
  omega

theorem limit (fit : Fits F B) (pt : Point s g B.early) :
    (Startup.route pt).offset≤s.δ := by
  rcases pt with (x|z)|⟨a,v⟩
  · change ((x.val:Nat):Int)≤_
    have := F.space.facts;have := F.space.large
    have := x.isLt;have := fit.width;omega
  · exact Int.natCast_nonneg _
  change Terminal.relative (Ys:=B.Ys) v≤_
  have : v.val<(2000*B.Ys).toNat+1 := v.isLt
  have : 0<B.Ys := B.size.2.2.2
  have fx := fit.room
  unfold Startup.radius at fx
  unfold Terminal.relative
  have := F.space.large
  have := B.wide
  omega

theorem path_limit (ok : F.highOK S t i) (path : Survey.Route s g)
    (small : path.offset≤s.δ) :
    Survey.path (T:=T) (R:=R) t i path ≤ (F.line t).next i + s.δ := by
  have := (F.line t).next_adv i
  unfold Survey.path
  split
  · omega
  next a _ =>
    unfold Survey.far
    split
    · next e =>
      have := (e.choose_spec.known ok (Nat.le_of_lt_succ a.1.isLt)
        (Nat.succ_pos _) a.2.isLt).through
      omega
    omega
end
end GSH.Relocation


