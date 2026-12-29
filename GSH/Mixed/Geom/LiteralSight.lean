module

public import GSH.Mixed.Geom.SightFinding

@[expose] public section

/-! A failed literal test anywhere on the initial interval
produces an actual first break, not a hypothetical angular
guess. Its terminal phase can serve the ordinary fallback. -/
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


theorem silent_at (lane : InLane (F.actual t proof) W w o window origin i)
    (from₀ : i≤x) (to₀ : x≤i+(g.G:Int)) :
    plainAt T R t x := by
  have := lane.bounds
  have := g.big
  have := g.thick
  exact ⟨by omega,lane.corridor.silent lane.text (by omega) (by omega)⟩

theorem literal_sight (fit : Fits F B)
    (lane : InLane (F.actual t proof) W w o window origin i)
    (lit : Circuit.literal (line R.letter (letters t)) (aliveAt t) x y ρ f)
    (from₀ : i≤x) (wide : ρ.q≤y) (to₀ : x+y≤i+(g.G:Int)) :
    ∃ r : Nat, Circuit.Sight (line R.letter (letters t)) (plainAt T R t) x y ρ f r := by
  have := ρ.pos
  have := ρ.size
  have := fit.scale
  have clean : CleanRun T R t x.toNat (x+y).toNat ρ.q.toNat f := by
    refine ⟨by rw [Int.toNat_of_nonneg (by omega)];exact lit.1,by omega,?_⟩
    intro a l h
    have occ := (silent_at lane (x:=a) (by omega) (by omega)).2
    rw [Int.toNat_natCast] at occ
    exact Prod.ext ((signal_label T _ _ _).trans (lit.2.1 a (by omega) (by omega))) occ
  obtain ⟨r,endAt,_,e⟩ := FirstBreak.exists_later clean (by omega) (clean.inside (by omega))
  have hit : Periods.Broken T R t x.toNat r ρ.q.toNat f :=
    ⟨e.toCleanRun,by omega,e.fails⟩
  have see := emits (ρ:=ρ) (later₀:=y) hit (by omega) (by omega)
  rw [Int.toNat_of_nonneg (by omega)] at see
  exact ⟨r,see⟩

theorem find_sight (fit : Fits F B) (high : F.highOK S t i)
    (sight : Circuit.Sight (line R.letter (letters t)) (plainAt T R t) x y ρ f r)
    (start₀ : x≤(i:Int)+probe F B t i)
    (far : (i:Int)+probe F B t i+5*B.Ys≤r) :
    ∃ c, Finding F B t i r ρ.q.toNat f c := by
  have look : B.look (line R.letter (letters t)) (plainAt T R t) i (F.zeta t i) ρ f r := by
    unfold Circuit.look
    rw [fit.positionAt,Int.natCast_add]
    exact sight.atNext start₀ far
  obtain ⟨c,e,_⟩ := of_look look fit high
  rw [Int.toNat_natCast] at e
  exact ⟨c,e⟩

end
end GSH.Startup
