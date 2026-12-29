module

public import GSH.Mixed.Geom.TracedLane
public import GSH.Startup.Status
public import GSH.Lookout.Barriers

@[expose] public section

/-! Signed inspection of the current physical spelling. A
negative coordinate, a stamp, and a true end all interrupt a
clean sight, whereas a stamp alone does not interrupt literal
power tests. -/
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


def aliveAt (t : Tape A M Y g.d) (x : Int) := 0≤x ∧ x<headAt t
def plainAt (T : Action A M V) (R : Raw A g) (t : Tape A M Y g.d) (x : Int) :=
  0≤x ∧ (observed T R t x.toNat).2=none

theorem plainAt.alive (yes : plainAt T R t x) : aliveAt t x := by
  have := (signal_clear _ _ _ _).mp yes.2
  exact ⟨yes.1,by omega⟩

theorem word_at (yes : CleanRun T R t i r q f) (l : i≤x) (h : x<r) :
    line R.letter (letters t) x=f x ∧ plainAt T R t x := by
  have first := yes.label (i:=x.toNat) (by omega) (by omega)
  rw [Int.toNat_of_nonneg (by omega)] at first
  exact ⟨first,by omega,congrArg Prod.snd (yes.read _ (by omega) (by omega))⟩

theorem emits (yes : Periods.Broken T R t i r q f) (pitch : ρ.q=q)
    (long : (i:Int)+later₀≤r) :
    Circuit.Sight (line R.letter (letters t)) (plainAt T R t) i later₀ ρ f r := by
  refine ⟨pitch ▸ yes.run.least,long,fun _ l h => (word_at yes.run l h).1,
    fun _ l h => (word_at yes.run l h).2,?_⟩
  intro ok same
  apply yes.broken
  exact Prod.ext ((signal_label T _ _ _).trans same)
    (by exact Int.toNat_natCast r ▸ ok.2)

theorem reading (yes : Circuit.Sight (line R.letter (letters t)) (plainAt T R t) i
    later₀ ρ f r) (pitch : ρ.q=q) (small : q≤g.d) (long : (q:Int)≤later₀) :
    Periods.Broken T R t i r q f := by
  have := yes.long
  refine ⟨⟨by rw [←pitch];exact yes.least,small,?_⟩,by omega,?_⟩
  · intro x l h
    have k := (yes.clean x (by omega) (by omega)).2
    rw [Int.toNat_natCast] at k
    exact Prod.ext ((signal_label T _ _ _).trans (yes.word x (by omega) (by omega))) k
  intro eq
  have y : (observed T R t r).2=none := congrArg Prod.snd eq
  exact yes.stop ⟨Int.natCast_nonneg _,by rwa [Int.toNat_natCast]⟩
    ((signal_label T _ _ _).symm.trans (congrArg Prod.fst eq))

end
end GSH.Startup
