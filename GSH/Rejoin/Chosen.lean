module

public import GSH.Rejoin.Static

@[expose] public section

/-! A nondefault start in the absence of a seam mark can only
come from the selected terminal occurrence. -/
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

open Pulse
variable {sd : TPoint B.Ys → ι} {p₀ : ι} {stamp : M}

def FixedBy (h : ι) (d : Option (Directed (Call p M V) V ι)) :=
  ∃ z, d=some (z,some h)

theorem firstOr {d d' : Option (Directed (Call p M V) V ι)}
    (yes : FixedBy p₀ (d.or d')) : FixedBy p₀ d ∨ FixedBy p₀ d' := by
  cases d with
  | none => exact .inr yes
  | some a => exact .inl yes

theorem readOut (a : Station.Calls p M V ι K.n)
    (yes : (S.issued a f x x' stamp).start=some p₀) :
    ∃ v z, FixedBy p₀ ((S.screen a x).rule v z) := by
  let n := High.track S.G.Z f x
  let m := Scan.tape (High.block T f) n K.n
  let k := Pulse.flags S.F.toFrame x n
  refine ⟨m,k,?_⟩
  change (Pulse.issue K.B (S.screen a x).rule m k).start=some p₀ at yes
  unfold Pulse.issue at yes
  cases h : (S.screen a x).rule m k with
  | none => rw [h] at yes;contradiction
  | some d =>
    obtain ⟨u₀,q₀⟩ := d
    rw [h] at yes
    change q₀=some p₀ at yes
    subst q₀
    exact ⟨_,rfl⟩

theorem fallback (w₀ : High.Vector M K.n) (k : Flags K.n) :
    ¬ FixedBy (p:=p) (M:=M) (V:=V) p₀
      (S.G.recorded S.combine (S.F.read x) w₀ k) := by
  rintro ⟨l,e₁⟩
  cases e : S.F.read x with
  | none => rw [e] at e₁;contradiction
  | some d =>
    obtain ⟨u₀,q₀⟩ := d
    rw [e] at e₁
    simp only [Core.recorded,Pulse.filter] at e₁
    split at e₁ <;> simp [Station.combine,cross] at e₁

theorem directed (w₀ : High.Vector M K.n) (k : Flags K.n)
    (yes : FixedBy (p:=p) (M:=M) (V:=V) p₀
      (Pulse.extra (Terminal.informed C₀ N ι x (some v)) w₀ k)) : False := by
  obtain ⟨l,d⟩ := yes
  simp only [Terminal.informed,Option.bind_some] at d
  split at d
  · unfold Terminal.indication at d
    generalize N.action _ _ _ _ _=m at d
    cases m with
    | none => contradiction
    | some b =>
      simp only [Option.map_some,Pulse.extra,Pulse.ask] at d
      split at d <;> simp [Terminal.direct] at d
  · contradiction

theorem emission
    (yes : (S.issued (B.calls sd none x (some v)) f x x' stamp).start=some p₀) :
    ∃ k, sd k=p₀ ∧ ∃ t₀ out, B.emitted v x t₀ out k := by
  obtain ⟨m,k,h⟩ := readOut _ yes
  simp only [Station.screen,Decision.rule,Circuit.calls,Option.none_or,arrange,prior] at h
  rcases firstOr h with a₁|a₁
  · exact (directed m k a₁).elim
  rcases firstOr a₁ with q₀|q₀
  · obtain ⟨d,h⟩ := q₀
    rw [Circuit.terminal] at h
    cases p : B.selected (some v) x with
    | none => rw [p] at h;contradiction
    | some e =>
      obtain ⟨t₀,out,l⟩ := e
      obtain ⟨_,eq,h₁⟩ := B.chosen p
      cases Option.some.inj eq
      rw [p,Option.map_some] at h
      simp only [Pulse.extra,Pulse.ask] at h
      split at h
      · exact ⟨l,Option.some.inj (Prod.mk.inj (Option.some.inj h)).2,_,_,h₁⟩
      · contradiction
  · exact (fallback m k q₀).elim

end
end GSH.Rejoin
