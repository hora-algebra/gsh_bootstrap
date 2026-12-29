module

public import GSH.Rejoin.Paths

@[expose] public section

/-! A default start can also be read from the common suffix. -/
set_option autoImplicit false
namespace GSH.Rejoin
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


structure Ground (F : Almanac T R s C L Y) (t : Tape A M Y g.d)
    (i j : Nat) (y : Int) (d : Nat) : Prop where
  phase : (j:Int)+y=(F.chart t).scalar i+(d:Int)
  early : j ≤ (F.chart t).scalar i+d+s.R
  away : d=0 ∨ ∃ k n, GSH.Sites.Low s (observed T R t) k n ∧
     k ≤ i+200*s.R ∧ i+d+500*s.R ≤ n

theorem Facing.base (a₁ : Facing F B t i j h₀ β y 0) (bound : S.F.N.toNat≤g.d) :
    Ground F t i j y 0 := by
  have := a₁.width
  have := a₁.point
  have := F.space.facts
  have : i≤(F.chart t).scalar i := (F.P.range _ _ i).1
  exact ⟨by simpa using a₁.offset,by omega,.inl rfl⟩

namespace Ground
variable (a₁ : Ground F t i j y d)
include a₁

theorem land (ok : F.highOK S t i) (live : j≤F.stop t) : Boundary.Land F t i j y := by
  have eq := a₁.phase
  have := a₁.early
  have := Startup.scalar F t i
  rcases a₁.away with h|⟨m,n,p,q,r⟩
  · exact Boundary.direct ok live (by omega) (by omega)
  · exact Boundary.shifted ok live p q r a₁.early (by omega)

theorem pick (h : WellFormed L t) (v : Bool) :
    (F.line t).pick ((F.chart t).scalar i+Almanac.extra s v)=
    (F.line t).pick ((F.chart t).scalar i+d+Almanac.extra s v) := by
  rcases a₁.away with eq|⟨m,n,p,q,r⟩
  · rw [eq,Nat.add_zero]
  let A₀ := F.actual t h
  have z : i ≤ (F.chart t).scalar i+s.R ∧ (F.chart t).scalar i ≤ i+s.R :=
    A₀.chart.close i
  have := F.space.align
  have := F.space.facts
  unfold Almanac.extra
  apply A₀.ends.same_gap A₀.signals p
  all_goals split <;> omega

end Ground

theorem picked (h : Boundary.Suffix F t u j j') (late : j+s.δ+200*s.R≤n)
    (eq : n+j'=n'+j) :
    (F.line t).pick n+j'=(F.line u).pick n'+j := by
  let k := n-j
  have rel := h.right (n:=k) (by unfold k;omega)
  have same : ((F.line t).suffix j).pick k=((F.line u).suffix j').pick k := by
    unfold Recall.Line.pick
    rw [←rel.stop]
    exact search_change rel.read
  rw [show n=j+k by unfold k;omega,show n'=j'+k by unfold k;omega,
    Recall.Line.pick_suffix (P:=F.line t) h.shield.left,
    Recall.Line.pick_suffix (P:=F.line u) h.shield.right,same]
  omega

end
end GSH.Rejoin
