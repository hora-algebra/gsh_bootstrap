module

public import GSH.Mixed.Geom.DayPiece

@[expose] public section

/-! Transfer the entire steady response to a later high visit without matching labels at the earlier high. -/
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

namespace DaySite
variable (h : DaySite F t u j j' n)
include h

theorem value (delay : s.δ+200*s.R≤n) (ok : F.highOK S t (j+n)) :
    Intervals.value L (Intervals.zone s) b q t (j+n) (j+r)=
      Intervals.value L (Intervals.zone s) b q u (j'+n) (j'+r) := by
  cases e : Intervals.value L (Intervals.zone s) b q t (j+n) (j+r) with
  | some z => exact (h.source delay ok e).symm
  | none =>
    cases a : Intervals.value L (Intervals.zone s) b q u (j'+n) (j'+r) with
    | some z => rw [←e,h.symm.source delay ((h.ok delay S).mp ok) a]
    | none => rfl

theorem item (delay : s.δ+200*s.R≤n) (ok : F.highOK S t (j+n)) (thin : rad≤50000000*s.R)
    (ahead : n≤r) (b q cap₀ : Nat) (stride : Int) :
    (Startup.Reading F).item rad cap₀ stride b q t (j+n) (j+r)=
    (Startup.Reading F).item rad cap₀ stride b q u (j'+n) (j'+r) := by
  have d : s.δ+200*s.R≤r := Nat.le_trans delay ahead
  unfold Survey.Reading.item
  rw [h.allowed ahead d thin,h.raw d thin,show j+r-(j+n)=j'+r-(j'+n) by omega]
  congr 1
  exact h.value delay ok

theorem report (delay : s.δ+200*s.R≤n) (ok : F.highOK S t (j+n)) (thin : rad≤50000000*s.R)
    (b q cap₀ : Nat) (stride : Int) :
    (Startup.Reading F).report rad cap₀ stride b q t (j+n)=
    (Startup.Reading F).report rad cap₀ stride b q u (j'+n) := by
  have late : 0<n := by have := F.space.facts;omega
  by_cases a : ∃ r, Survey.Departure T R t (j+n) b q r
  · obtain ⟨r,v⟩ := a
    have := v.size
    rw [(Startup.Reading F).found rad cap₀ stride v,
      (Startup.Reading F).found rad cap₀ stride (h.transfer late v)]
    have k := h.item delay ok thin (r:=r-j) (by omega) b q cap₀ stride
    rw [show j+(r-j)=r by omega] at k
    rw [k]
  rw [Survey.Reading.report,Survey.Reading.report,dite_eq_right a,dite_eq_right (h.absence late a)]

theorem scan (delay : s.δ+200*s.R≤n) (ok : F.highOK S t (j+n)) (E₀ : Terminal.Early γ C₀) :
    Startup.scan F E₀ t (j+n)=Startup.scan F E₀ u (j'+n) := by
  unfold Startup.scan Survey.Reading.input
  rw [h.pocket delay (show radius s≤50000000*s.R from Nat.le_refl _)]
  congr 1
  funext b q
  exact h.report delay ok (Nat.le_refl _) _ _ _ _

theorem calls (delay : s.δ+200*s.R≤n) (ok : F.highOK S t (j+n)) (B : Circuit γ C₀ N) (table : Y → Intervals.Table s S)
    (ν : Int) :
    (desk F B table ν).calls t (j+n)=(desk F B table ν).calls u (j'+n) :=
  congrArg (policy g B.early table ν B.horizon_pos).decide (h.scan delay ok B.early)

theorem data (delay : s.δ+200*s.R≤n) (B : Circuit γ C₀ N) (table : Y → Intervals.Table s S)
    (ν : Int) :
    F.highData S (desk F B table ν) t (j+n)=F.highData S (desk F B table ν) u (j'+n) := by
  have late : s.R≤n := by have := F.space.large;omega
  rw [Almanac.highData,Almanac.highData,←h.ok delay]
  split
  next ok =>
    have e := h.total_eq delay
    unfold total at e
    simp only [Almanac.compute,Station.inspect,Station.words,h.letters_eq delay ok,e,
      h.calls delay ok,h.zeta late]
  rfl

theorem steady (delay : s.δ+200*s.R≤n) (B : Circuit γ C₀ N) (table : Y → Intervals.Table s S)
    (ν : Int) :
    F.steady S (desk F B table ν) t (j+n)=F.steady S (desk F B table ν) u (j'+n) := by
  rw [Almanac.steady,Almanac.steady,h.data delay]

end DaySite
end
end GSH.Follow
