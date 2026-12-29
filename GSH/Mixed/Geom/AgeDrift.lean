module

public import GSH.Mixed.Geom.NearbyAge

@[expose] public section

/-! Bound the drift from the veto age at one ordinary gap
to every unshifted extra of this phase, independently of
the observed endpoint and the location of the aligned copy. -/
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


theorem signed_error {q t r d : Int}
    (pos : 0<q) (rem : 0≤t) (tiny : t<q)
    (h : x≤y+d) (k : y≤x+d) :
    let e := -((y-r+t)/q)-((r-x)/q);
    -(d+2*q)≤e ∧ e≤d+2*q := by
  have e := Int.mul_ediv_add_emod (y-r+t) q
  have f := Int.mul_ediv_add_emod (r-x) q
  have := Int.emod_nonneg (y-r+t) (show q≠0 by omega)
  have := Int.emod_lt_of_pos (y-r+t) pos
  have := Int.emod_nonneg (r-x) (show q≠0 by omega)
  have := Int.emod_lt_of_pos (r-x) pos
  let u := -((y-r+t)/q)-((r-x)/q)
  have b : -(d+2*q)≤q*u ∧ q*u≤d+2*q := by
    rw [show q*u= -(q*((y-r+t)/q))-q*((r-x)/q) by
      unfold u;rw [Int.mul_sub,Int.mul_neg]]
    omega
  change -(d+2*q)≤u ∧ u≤d+2*q
  rcases Int.le_total 0 u with lo|hi
  · have := Int.mul_le_mul_of_nonneg_right (show 1≤q by omega) lo
    rw [Int.one_mul] at this
    omega
  have := Int.mul_le_mul_of_nonneg_right (show 1≤q by omega)
    (show 0≤ -u by omega)
  rw [Int.one_mul,Int.mul_neg] at this
  omega

theorem Recovery.drift
    (h : Recovery F B W w t origin i x y ρ f r c G)
    (seat : Seated W F B) (room : s.δ≤W.pre)
    (early : i≤e) (short : e≤i+100*(s.R:Int)) (first : x≤i+100*(s.R:Int)) :
    let y' := directedAge R G.q (shift f r) r e;
    -π.Z≤y'-((r:Int)-x)/ρ.q ∧ y'-((r:Int)-x)/ρ.q≤π.Z := by
  have least : Least G.q f := by rw [h.trace.period];exact h.picked.hit.run.run.least
  have sz := residue_small R (shifted_least least r)
  have := h.trial
  have eq := signed_error (x:=x) (y:=e) (d:=100*(s.R:Int)) (r:=r) least.1
    (Int.natCast_nonneg _) (Int.ofNat_lt.mpr sz) (by omega) (by omega)
  have := F.space.large
  have := seat.earlyLeft
  have := h.trace.run.small
  have := W.wide
  dsimp only [directedAge] at *
  rw [←h.period]
  omega

end
end GSH.Startup
