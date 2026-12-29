module

public import GSH.Mixed.Geom.SightSides

@[expose] public section

/-! Transfer the ordinary agreement readings and the veto at
the prescribed short offset, including their actual terminal
indices. The literal gap case additionally uses the common
first letter from TwinSuffix.labels. -/
set_option autoImplicit false
namespace GSH.Boundary
open Startup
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

variable {off x' r₀ r₁ : Int} {f' : Line A} {h : Suffix F t u a b}


namespace Suffix
variable (sides : Suffix F t u a b)
include sides

theorem scope (pos : 0≤B.reach) (last : r₀+b=r₁+a)
    (see : B.scopeAt (line R.letter (letters t)) (plainAt T R t) a ρ f r₀) :
    B.scopeAt (line R.letter (letters u)) (plainAt T R u)
      b ρ (shift f ((a:Int)-b)) r₁ := by
  have := B.size
  exact sides.sight (by omega) (by omega) last (by omega) see

theorem restrict (pos : 0<off)
    (no : B.restriction (line R.letter (letters t)) (plainAt T R t) off a) :
    B.restriction (line R.letter (letters u)) (plainAt T R u) off b := by
  intro j f₁ r small far sight
  have := B.size
  have alt := sides.symm.sight (x':=a+off) (r₁:=r+((a:Int)-b))
    (by omega) (by omega) (by omega) (by omega) sight
  have test := no _ _ _ small (by omega) alt
  rw [show r+((a:Int)-b)-a=r-b by omega] at test
  exact test

theorem literal (first : line R.letter (letters t) a=line R.letter (letters u) b)
    (after : (a:Int)≤x) (pos : x+b=x'+a)
    (lit : Circuit.literal (line R.letter (letters t)) (aliveAt t) x y ρ f) :
    Circuit.literal (line R.letter (letters u)) (aliveAt u)
      x' y ρ (shift f ((a:Int)-b)) := by
  refine ⟨shifted_least lit.1 _,?_,?_⟩
  · intro z l h
    exact (sides.all first (x:=a-(b:Int)+z) (x':=z) (by omega) (by omega)).symm.trans
      (lit.2.1 _ (by omega) (by omega))
  intro z l h
  exact (sides.alive (x:=a-(b:Int)+z) (x':=z) (by omega) (by omega)).mp
    (lit.2.2 _ (by omega) (by omega))

theorem openAt (first : line R.letter (letters t) a=line R.letter (letters u) b)
    (ok : B.Open (line R.letter (letters t)) (plainAt T R t) (aliveAt t) a) :
    B.Open (line R.letter (letters u)) (plainAt T R u) (aliveAt u) b := by
  refine ⟨?_,?_,sides.restrict ?_ ok.ban⟩
  · rintro ⟨h,j,f,h₀,h₁,lit⟩
    exact ok.huge ⟨h,j,_,h₀,h₁,sides.symm.literal first.symm (by omega) (by omega) lit⟩
  · rintro ⟨j,f,small,lit⟩
    exact ok.tiny ⟨j,_,small,sides.symm.literal first.symm (by omega) (by omega) lit⟩
  have := S.width_bounds
  unfold Circuit.threshold
  omega

end Suffix
end
end GSH.Boundary
