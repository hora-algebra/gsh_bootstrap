module

public import GSH.Mixed.Geom.SightTrigger

@[expose] public section

/-! Converting the literal vetoes into genuine phases on
the projected lane. No arithmetical threshold is used in the
language describing a hypothetical right. -/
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
variable (fit : ContactFit W F B)
include fit

theorem width (t : Tape A M Y g.d) (i : Nat) :
    (probe F B t i:Int)≤2*B.Ys ∧ 100*B.Ys≤g.base := by
  have e := fit.fits.digit t i
  have := fit.fits.width
  have := fit.fits.short
  have := fit.fits.reach
  have := W.margins
  have := fit.early
  have := B.wide
  have := fit.fits.scale
  unfold Digit at e
  change (((F.zeta t i:Int)+B.reach).toNat:Int)≤_ ∧ _
  omega

theorem bounds (ρ : CountClock.Pitch π) :
    40*B.Ys≤ρ.q*(40*N.s.C) ∧ ρ.q*(40*N.s.C)≤g.base := by
  have := ρ.size
  have := fit.fits.scale
  have := W.late
  have m := Nat.mul_le_mul_right g.d (show 40*W.C≤100*W.C by omega)
  have := fit.early
  have := ρ.pos
  rw [fit.count,Int.mul_comm ρ.q]
  have h := Int.mul_le_mul_of_nonneg_left (show (1:Int)≤ρ.q by omega)
    (show 0≤40*(W.C:Int) by omega)
  have k := Int.mul_le_mul_of_nonneg_left (show ρ.q≤(g.d:Int) by omega)
    (show 0≤40*(W.C:Int) by omega)
  rw [Int.mul_one] at h
  rw [show 40*(W.C:Int)*g.d=((40*W.C*g.d:Nat):Int) by
    rw [Int.natCast_mul,Int.natCast_mul];rfl] at k
  omega

variable (lane : InLane (F.actual t proof) W w o window origin i)
    (lo : i≤x)
include lane lo

theorem big (onset : x+P.pad≤i+(probe F B t i:Int))
    (hit : Circuit.widePower (N:=N) (line R.letter (letters t)) (aliveAt t) x) :
    ∃ y ρ f r, Trigger F B t i x y ρ f r := by
  obtain ⟨h,ρ,f,h₀,h₁,lit⟩ := hit
  have := fit.width t i
  have := fit.bounds ρ
  have := B.wide
  have := ρ.size
  have := g.big
  obtain ⟨r,sight⟩ := literal_sight fit.fits lane lit (by omega) (by omega) (by omega)
  have := sight.long
  exact ⟨x+h,ρ,f,r,by omega,by omega,by omega,
    sight.atNext (Int.le_refl _) (by omega),.big (by omega) sight.long⟩

theorem tiny (onset : x+P.pad≤i+(probe F B t i:Int))
    (hit : B.tinyPower (line R.letter (letters t)) (aliveAt t) x) :
    ∃ y ρ f r, Trigger F B t i x y ρ f r := by
  obtain ⟨ρ,f,small,lit⟩ := hit
  have := fit.width t i
  have := B.wide
  have := ρ.size
  have := P.pp
  have := g.big
  obtain ⟨r,sight⟩ := literal_sight fit.fits lane lit (by omega) (by omega) (by omega)
  have := sight.long
  exact ⟨x,ρ,f,r,lo,by omega,by omega,
    sight.atNext (Int.le_refl _) (by omega),.tiny rfl small sight.long⟩

end ContactFit
end
end GSH.Startup
