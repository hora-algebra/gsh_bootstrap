module

public import GSH.Mixed.Geom.LiteralSight

@[expose] public section

/-! The ordinary right's weaker scope starts at the physical
cut and need not recover the source or the earlier letters. -/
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


def scopeWidth (B : Circuit γ C₀ N) := (S.F.N+B.reach).toNat

abbrev Probed (T : Action A M V) (R : Raw A g) (B : Circuit γ C₀ N)
    (t : Tape A M Y g.d) (j r q : Nat) (f : High.Line A) :=
  Periods.Match T R t j (scopeWidth B) (3*B.Ys).toNat q r f

theorem Fits.scope (fit : Fits F B) :
    B.scopeAt (line R.letter (letters t)) (plainAt T R t) j ρ f r ↔
      Probed T R B t j r ρ.q.toNat f := by
  have := B.size
  have := ρ.pos
  have := ρ.size
  have := fit.reach
  have := fit.scale
  have := B.wide
  have pos : (j:Int)+S.F.N+B.reach=((j+scopeWidth B:Nat):Int) := by
    unfold scopeWidth;omega
  rw [Circuit.scopeAt,pos]
  constructor
  · intro e
    exact ⟨by have := e.long;omega,reading e (by omega) (by omega) (by omega)⟩
  intro e
  exact emits e.run (by omega) (by have := e.long;omega)

theorem Finding.scoped (hit : Finding F B t i r q f c)
    (digit : Digit S.F.N x) (cut : (j:Int)=i+x) :
    B.scopeAt (line R.letter (letters t)) (plainAt T R t) j hit.tone f r :=
  hit.look.scopeAt (hit.fits.digit _ _) digit cut

theorem Finding.probed (hit : Finding F B t i r q f c)
    (digit : Digit S.F.N x) (cut : (j:Int)=i+x) : Probed T R B t j r q f := by
  have e := hit.fits.scope.mp (hit.scoped digit cut)
  change Probed T R B t j r (q:Int).toNat f at e
  rwa [Int.toNat_natCast] at e

theorem Fits.look_iff (fit : Fits F B) :
    B.look (line R.letter (letters t)) (plainAt T R t) i (F.zeta t i) ρ f r ↔
      Detect F B t i r ρ.q.toNat f := by
  have := B.size
  have := ρ.pos
  have := ρ.size
  have := fit.scale
  have := B.wide
  rw [Circuit.look,fit.positionAt]
  constructor
  · intro e
    exact ⟨by change _+(5*B.Ys).toNat≤_;have := e.long;omega,
      reading e (by omega) (by omega) (by omega)⟩
  intro e
  have h := e.long
  change _+(5*B.Ys).toNat≤_ at h
  exact emits e.run (by omega) (by omega)

end
end GSH.Startup
