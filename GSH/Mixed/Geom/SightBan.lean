module

public import GSH.Mixed.Geom.SightWide

@[expose] public section

/-! The third ordinary veto supplies the named age that
witnesses validity of the short replacement band. -/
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
variable {window origin : Nat} {proof : WellFormed L t} {G : Run A}
    {later₀ : Int} {P₀ : Pins W}


namespace ContactFit
variable (fit : ContactFit W F B) (lo : i≤x)
include fit lo

theorem ban (onset : x+Circuit.threshold S≤i+(probe F B t i:Int))
    (hit : ¬B.restriction (line R.letter (letters t)) (plainAt T R t)
      (Circuit.threshold S) x) :
    ∃ y ρ f r, Trigger F B t i x y ρ f r := by
  obtain ⟨ρ,bad⟩ := Classical.not_forall.mp hit
  obtain ⟨f,bad⟩ := Classical.not_forall.mp bad
  obtain ⟨r,bad⟩ := Classical.not_forall.mp bad
  have e := Classical.not_imp.mp bad
  have h := Classical.not_imp.mp e.2
  have v := Classical.not_imp.mp h.2
  have loss := Classical.byContradiction v.2
  have := fit.width t i
  have := B.tower
  have := B.size
  have := h.1
  have good : 0≤Circuit.threshold S := by have := S.width_bounds;unfold Circuit.threshold;omega
  have seen : Circuit.Sight (line R.letter (letters t)) (plainAt T R t)
      (x+Circuit.threshold S) (3*B.Ys) ρ f r.toNat := by
    rw [Int.toNat_of_nonneg (by omega)]
    exact v.1
  exact ⟨x+Circuit.threshold S,ρ,f,r.toNat,by omega,onset,by omega,seen,.ban rfl e.1
    (by omega) (by rw [Int.toNat_of_nonneg (by omega)];exact loss)⟩

theorem lost (lane : InLane (F.actual t proof) W w o window origin i)
    (first : x+P.pad≤i+(probe F B t i:Int))
    (second : x+Circuit.threshold S≤i+(probe F B t i:Int))
    (hit : ¬B.Open (line R.letter (letters t)) (plainAt T R t) (aliveAt t) x) :
    ∃ y ρ f r, Trigger F B t i x y ρ f r := by
  by_cases a : Circuit.widePower (N:=N) (line R.letter (letters t)) (aliveAt t) x
  · exact fit.big lane lo first a
  by_cases b : B.tinyPower (line R.letter (letters t)) (aliveAt t) x
  · exact fit.tiny lane lo first b
  exact fit.ban lo second (fun h => hit ⟨a,b,h⟩)

end ContactFit
end
end GSH.Startup
