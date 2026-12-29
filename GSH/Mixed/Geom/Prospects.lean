module

public import GSH.Mixed.Geom.GenuineHarbor

@[expose] public section

/-! Every required prospective phase exists. In particular
a literal match that was tested past the interior of the
offered zone must have ended within it. -/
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


namespace Seated
variable (seat : Seated W F B)
    (lane : InLane (F.actual t proof) W w o window origin i)
include seat lane

theorem interior (first : i≤y) (near : y≤i+Circuit.gate S)
    (lit : Circuit.literal (line R.letter (letters t)) (aliveAt t) y e ρ f) :
    y+e≤i+(g.G:Int) := by
  apply Classical.byContradiction
  intro h
  have := seat.fits.gate
  have := g.big
  have := g.thick
  have := B.wide
  have := seat.fits.scale
  have := ρ.size
  have := seat.width t i
  let span := (i:Int)+g.G-y
  have len' : y+span=i+(g.G:Int) := by unfold span;omega
  have obs : Circuit.literal (line R.letter (letters t)) (aliveAt t) y span ρ f :=
    ⟨lit.1,fun _ l h => lit.2.1 _ l (by omega),fun _ l h => lit.2.2 _ l (by omega)⟩
  obtain ⟨r,sight⟩ := literal_sight seat.fits lane obs first (by omega) (by omega)
  have := sight.long
  obtain ⟨G,own⟩ := seat.land lane first near
    (sight.atNext (Int.le_refl _) (by omega))
  have := (own.bounds lane).2.2.2.2
  have := own.trace.last
  omega

theorem actual_phase (first : i≤y) (near : y≤i+Circuit.gate S)
    (wide : 100*B.Ys≤e)
    (lit : Circuit.literal (line R.letter (letters t)) (aliveAt t) y e ρ f) :
    ∃ r G, y+e≤(r:Nat) ∧ Landing F B W w t origin i y ρ f r G := by
  have := B.wide
  have := ρ.pos
  have := ρ.size
  obtain ⟨r,sight⟩ := literal_sight seat.fits lane lit first (by omega)
    (seat.interior lane first near lit)
  obtain ⟨G,land⟩ := seat.land lane first near
    (sight.atNext (Int.le_refl _) (by have := sight.long;omega))
  exact ⟨r,G,sight.long,land⟩

theorem prospects :
    B.Prospects (line R.letter (letters t)) (plainAt T R t) (aliveAt t) i := by
  intro y e ρ f first near wide lit
  obtain ⟨r,G,last,h⟩ := seat.actual_phase lane first near wide lit
  exact ⟨r,basePoint R G origin i,G.count R,last,h.harbor seat lane⟩

end Seated
end
end GSH.Startup
