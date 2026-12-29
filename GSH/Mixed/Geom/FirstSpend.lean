module

public import GSH.Mixed.Geom.FirstRange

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


set_option maxHeartbeats 1200000 in
theorem request_limit (fit : Fits F B) (ok : F.highOK S t i)
    (table : Y → Intervals.Table s S) (ν : Int) :
    F.requestAt S (desk F B table ν) t i ≤ (F.line t).next i + 3*s.δ := by
  have where₀ : F.whereAt S (desk F B table ν) t i ≤ (F.line t).next i + s.δ := by
    unfold Almanac.whereAt
    split
    · have := (F.line t).next_adv i
      have := F.space.room;have := F.space.large
      have e : (F.chart t).scalar i<i+s.g := (F.P.range _ _ i).2
      omega
    next pt _ => exact path_limit ok (Startup.route pt) (limit fit pt)
  have := F.space.room
  have := F.space.large
  unfold Almanac.requestAt Almanac.extra
  split <;> omega

theorem first_limit (fit : Fits F B) (ok : F.highOK S t i)
    (table : Y → Intervals.Table s S) (ν : Int) :
    (F.line t).clock s.δ (F.firstAt S (desk F B table ν) t i) ≤
      (F.line t).clock s.δ i + 143*s.δ := by
  unfold Almanac.firstAt
  apply Nat.le_trans ((F.line t).wait_cost s.δ _)
  have := (F.line t).ordered s.δ (request_limit fit ok table ν)
  have := (F.line t).at_most s.δ (Nat.le_add_right ((F.line t).next i) (3*s.δ))
  have := (F.measured t ok.1).cost_high ok.2.1.1
  omega

theorem request_same (B : Circuit γ C₀ N) (laws : Laws T) (ready : F.SmoothCommon S t u i)
    (table : Y → Intervals.Table s S) (ν : Int) :
    F.requestAt S (desk F B table ν) t i=F.requestAt S (desk F B table ν) u i := by
  have data : F.highData S (desk F B table ν) t i=F.highData S (desk F B table ν) u i :=
    (Startup.prompt _ _ _ _ laws ready).1
  simp only [Almanac.requestAt,Almanac.whereAt,Almanac.clearance,←data]
  split
  · rw [ready.scalar]
  next pt _ => rw [show (desk F B table ν).path t i pt=(desk F B table ν).path u i pt
    from Survey.path_eq ready (Startup.route pt)]

end
end GSH.Relocation


