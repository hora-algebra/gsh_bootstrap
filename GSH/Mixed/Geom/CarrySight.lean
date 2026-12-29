module

public import GSH.Mixed.Geom.RememberHigh
public import GSH.Rejoin.Declare

@[expose] public section

/-! Local onset, the external bit and the complete
maximal-break reading depend only on these ordered prefixes. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom.Tape.SamePast
open GSH.Startup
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


variable (past : SamePast t u z)
include past

theorem letters_at (T : Action A M V) (lo : 0≤x) (hi : x+10*g.d<z) :
    line R.letter (letters t) x=line R.letter (letters u) x := by
  have eq := congrArg Prod.fst (past.observed (i:=x.toNat) T R (by omega))
  unfold Tape.observed at eq
  rw [signal_label,signal_label,Int.toNat_of_nonneg lo] at eq
  exact eq

theorem open_at (hi : x+10*g.d<z) :
    plainAt T R t x ↔ plainAt T R u x := by
  apply and_congr_right
  intro lo
  rw [past.observed T R (by omega)]

theorem run (hi : r+10*g.d≤z) :
    CleanRun T R t j r q f ↔ CleanRun T R u j r q f := by
  constructor
  · intro ok
    exact ⟨ok.least,ok.small,fun k lo endAt =>
      (past.observed T R (by omega)).symm.trans (ok.read k lo endAt)⟩
  intro ok
  exact ⟨ok.least,ok.small,fun k lo endAt =>
    (past.observed T R (by omega)).trans (ok.read k lo endAt)⟩

theorem onset (hi : i+Periods.cutoff S+10*g.d≤z) :
    Periods.test S (Periods.localLine R t i) (shift f i) ↔
    Periods.test S (Periods.localLine R u i) (shift f i) := by
  apply Periods.equivalent _ (fun _ _ _ => rfl)
  intro x lo lt
  exact past.letters_at T (by omega) (by omega)

theorem permit (early : i+Periods.cutoff S+10*g.d≤z) (hi : r+10*g.d≤z) :
    Periods.Permit S t R i r q f ↔ Periods.Permit S u R i r q f :=
  and_congr (past.run hi) (past.onset early)

theorem bit (early : i+Periods.cutoff S+10*g.d≤z) (hi : r+10*g.d≤z) :
    Rejoin.bit S R t i r q f=Rejoin.bit S R u i r q f := by
  unfold Rejoin.bit
  rw [past.permit early hi]

theorem sight (yes : Circuit.Sight (line R.letter (letters t)) (plainAt T R t)
      y later₀ ρ f r)
    (lo : 0≤y) (hi : r+10*g.d<z) :
    Circuit.Sight (line R.letter (letters u)) (plainAt T R u) y later₀ ρ f r := by
  refine ⟨yes.least,yes.long,?_,?_,?_⟩
  · intro x l h
    exact (past.letters_at T (by omega) (by omega)).symm.trans (yes.word x l h)
  · intro x l h
    exact (past.open_at (by omega)).mp (yes.clean x l h)
  intro clear
  rw [←past.letters_at T (by omega) (by omega)]
  exact yes.stop ((past.open_at (by omega)).mpr clear)

end
end GSH.Mixed.Geom.Tape.SamePast

