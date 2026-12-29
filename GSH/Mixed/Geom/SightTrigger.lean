module

public import GSH.Mixed.Geom.LossSupport
public import GSH.Mixed.Geom.SightScope

@[expose] public section

/-! A single failed ordinary trial supplies a complete actual
probe of the required earlier phase. The three causes remain
distinguished until the replacement family is chosen. -/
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


structure ContactFit (W : Control R) (F : Almanac T R s C L Y)
    (B : Circuit γ C₀ N) : Prop where
  fits : Fits F B
  count : N.s.C=W.C
  early : B.Ys≤W.C

theorem ContactFit.no_prefix (h : ContactFit W F B)
    (clear : B.Open (line R.letter (letters t)) (plainAt T R t) (aliveAt t) x)
    (pos : 0≤x) :
    NoPrefix W (letters t) x.toNat := by
  intro q f tiny least last spell
  have := h.fits.scale
  let j : CountClock.Pitch π := ⟨q,least.1,by omega⟩
  have eq : x+((j.q)*(40*N.s.C))=((x.toNat+40*W.C*q:Nat):Int) := by
    rw [h.count,Int.natCast_add,Int.toNat_of_nonneg pos,Int.natCast_mul,Int.natCast_mul]
    exact congrArg (x+·) (Int.mul_comm _ _)
  apply clear.huge
  refine ⟨0,j,f,Int.le_refl _,Int.le_of_lt P.pp,least,?_,?_⟩
  · rw [Int.add_zero,eq]
    rw [Int.toNat_of_nonneg pos] at spell
    exact spell
  rw [Int.add_zero,eq]
  intro a l r
  unfold aliveAt headAt
  omega

inductive Cause (B : Circuit γ C₀ N) (x z : Int) (ρ : CountClock.Pitch π) (r : Nat) : Prop
| big (early : z≤x+P.pad) (width : z+ρ.q*(40*N.s.C)≤r)
| tiny (early : z=x) (small : ρ.q≤γ.Q) (width : x+100*B.Ys≤r)
| ban (early : z=x+Circuit.threshold S) (small : ρ.q≤γ.Q)
    (length : B.step<2*((r:Int)-x)) (loss : N.banOrd (((r:Int)-x)/ρ.q))

structure Trigger (F : Almanac T R s C L Y) (B : Circuit γ C₀ N) (t : Tape A M Y g.d)
    (i : Nat) (x y : Int) (ρ : CountClock.Pitch π) (f : High.Line A) (r : Nat) : Prop where
  early : (i:Int)≤y
  start : y≤i+(probe F B t i:Int)
  size : i+(probe F B t i:Int)+12*B.Ys≤r
  sight : Circuit.Sight (line R.letter (letters t)) (plainAt T R t) y (3*B.Ys) ρ f r
  cause : Cause B x y ρ r


namespace Trigger
variable (p₁ : Trigger F B t i x y ρ f r)
include p₁

theorem found (fit : Fits F B) (site : F.highOK S t i) :
    ∃ c, Finding F B t i r ρ.q.toNat f c := by
  have := p₁.size
  have := B.size
  exact find_sight fit site p₁.sight p₁.start (by omega)

theorem starts (fit : Fits F B)
    (lane : InLane (F.actual t proof) W w o window origin i)
    (hit : Finding F B t i r ρ.q.toNat f c)
    (trace₀ : LaneTrace R w origin i (probe F B t i) r ρ.q.toNat f G) :
    (G.lo:Int)+i≤origin+y := by
  have := p₁.start
  have := p₁.early
  have := B.wide
  have := ρ.pos
  have := ρ.size
  have eq : y=((i+(y-i).toNat:Nat):Int) := by omega
  have see := p₁.sight
  rw [eq] at see
  have chk : Periods.Broken T R t (i+(y-i).toNat) r ρ.q.toNat f :=
    reading see (by omega) hit.hit.run.run.small (by omega)
  have le : probe F B t i≤s.R := fit.early _ _
  have := lane.trace_onset hit.hit chk.run fit.large (by omega) (by omega) trace₀
  omega

end Trigger
end
end GSH.Startup
