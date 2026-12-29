module

public import GSH.Rejoin.Source

@[expose] public section

/-! Terminal names refer to the selected local sample. In a rejoin
they are transported by replacing that sample, unchanged otherwise. -/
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


def name (E₀ : Early γ C₀) (v : Seed s g) : Point s g E₀ → Point s g E₀
  | .inl z => .inl z
  | .inr (_,k) => .inr (v,k)

theorem changes (ι' : Type) (φ : ι → ι') (x : Int) (o₀ : Option (Terminal.Survey A))
    (sd : TPoint B.Ys → ι) (sd' : TPoint B.Ys → ι') (eq : ∀ k, φ (sd k)=sd' k) :
    (B.calls sd none x o₀).redirect (some ∘ φ)=B.calls sd' none x o₀ := by
  have a : renameProbe (some ∘ φ) (Terminal.informed C₀ N ι x o₀)=
      Terminal.informed C₀ N ι' x o₀ := by
    cases o₀ with
    | none => rfl
    | some z =>
      simp only [Terminal.informed,Option.bind_some]
      split
      · unfold Terminal.indication
        simp only [renameProbe,Option.map_map]
        rfl
      · rfl
  have b : renameProbe (some ∘ φ) (B.terminal sd x o₀)=B.terminal sd' x o₀ := by
    rw [Circuit.terminal,Circuit.terminal]
    cases B.selected o₀ x with
    | none => rfl
    | some v =>
      simp only [renameProbe,Option.map_some,readdress,Terminal.direct,
        Option.bind_some,Function.comp_apply,eq]
  rw [Station.Calls.redirect,Circuit.calls,Circuit.calls]
  simp only [Option.map_none,a,b]

namespace Joint
variable (h : Joint F B t u i i' j j' q r r' f f' c c' h₀ β β' y e e')
include h

theorem compare
    (left : Script B t table W o w) (right : Script B u table W o' w')
    (free : ((desk F B table ν).calls t i).mark=none)
    (free' : ((desk F B table ν).calls u i').mark=none)
    (agree : B.calls (send B.early c.seed) none (F.zeta t i) (some (reply F B t i r c))=
      B.calls (send B.early c.seed) none (F.zeta u i') (some (reply F B u i' r' c'))) :
    ((desk F B table ν).calls u i').redirect (some ∘ name B.early c.seed)=
      (desk F B table ν).calls t i := by
  rw [h.first.start left free,h.second.start right free',agree]
  exact changes _ _ _ _ _ _ (fun _ => rfl)

end Joint

end
end GSH.Rejoin
