module

public import GSH.Mixed.Geom.CarrySight

@[expose] public section

/-! Transfer to a continued east on the genuine end of the
periodic spell. The natural end lies strictly before the
half-guard in both physical and retained coordinates. -/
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


variable {w' : Word A} {o' : Run A → Prior → Y}

namespace Landing
variable (land : Landing F B W w t origin i y ρ f r G)
include land

theorem offset (pos : j+origin=i+a) :
    (G.lo:Int)+j≤i+(a:Int)+Periods.cutoff S := by
  have := land.start
  have hi := land.near
  change y≤i+Periods.cutoff S at hi
  omega

theorem onset (lane : InLane (F.actual t proof) W w o window origin i)
    (flight : Flight P₀ w s origin a)
    (west : Portage F P₀ w w' o' t u i a j) :
    (G.lo:Int)+j≤i+(a:Int)+Periods.cutoff S :=
  land.offset (by rw [←west.coord];exact lane.position flight)

variable (lane : InLane (F.actual t proof) W w o window origin i)
include lane

theorem earlier : r+10*g.d<i+Trial.reach g ∧ G.hi<origin+Trial.reach g := by
  have bounds := land.bounds lane
  have lo := land.early
  have := land.trace.last
  have := land.spell.long
  have := B.wide
  have := land.fit.fits.scale
  have := g.positive
  have small := lane.size_bound
  have := (lane.inside land.trace.run (by omega) (by omega)).1
  have := Nat.mul_le_mul_left (1004*g.base) land.trace.run.small
  have := Trial.room W
  simp only [Nat.mul_assoc] at *
  omega

theorem recalled (part : Fragment R w w' 0 (a+g.G)) (lit : origin≤a)
    (past : SamePast t u (j+Trial.reach g)) (early : i≤j) :
    Landing F B W w' u origin i y ρ f r G := by
  have := land.earlier lane
  have := land.early
  have := land.bounds lane
  refine ⟨land.fit,land.early,land.near,past.sight land.spell (by omega) (by omega),
    part.yes land.trace.run (.inl rfl) (by omega),land.trace.near,land.trace.last,
    land.trace.period,land.trace.phase⟩

theorem permit (past : SamePast t u (j+Trial.reach g)) (early : i≤j) :
    Rejoin.bit S R t i r q f=Rejoin.bit S R u i r q f := by
  have := land.earlier lane
  have := Trial.room W
  apply past.bit _ (by omega)
  have := land.fit.fits.gate
  unfold Circuit.gate at this
  unfold Periods.cutoff
  omega

end Landing
end
end GSH.Startup

