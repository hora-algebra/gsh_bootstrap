module

public import GSH.Mixed.Geom.SightBan

@[expose] public section

/-! Each ordinary loss provides one concrete on-lane family,
with the same natural endpoint and the same table detection
for all choices of its replacement tag. -/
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


structure Recovery (F : Almanac T R s C L Y) (B : Circuit γ C₀ N)
    (W : Control R) (w : Word A) (t : Tape A M Y g.d)
    (origin i : Nat) (x y : Int) (ρ : CountClock.Pitch π) (f : High.Line A)
    (r : Nat) (c : Sample A M Y s g) (G : Run A) : Prop where
  fit : ContactFit W F B
  trial : i≤x
  claim : Trigger F B t i x y ρ f r
  picked : Finding F B t i r ρ.q.toNat f c
  trace : LaneTrace R w origin i (probe F B t i) r ρ.q.toNat f G
  onset : (G.lo:Int)+i≤origin+y
  key : origin<G.lo+2*s.δ
  small : R.top (G.count R)<1000
  count : G.count R<1002*g.base

theorem ContactFit.recover (fit : ContactFit W F B)
    (lane : InLane (F.actual t proof) W w o window origin i)
    (high : F.highOK S t i) (lo : i≤x)
    (first : x+P.pad≤i+(probe F B t i:Int))
    (second : x+Circuit.threshold S≤i+(probe F B t i:Int))
    (hit : ¬B.Open (line R.letter (letters t)) (plainAt T R t) (aliveAt t) x) :
    ∃ y ρ f r c G, Recovery F B W w t origin i x y ρ f r c G := by
  obtain ⟨y,ρ,f,r,tr⟩ := fit.lost lo lane first second hit
  obtain ⟨c,chosen⟩ := tr.found fit.fits high
  have short : probe F B t i≤s.R := fit.fits.early _ _
  obtain ⟨G,trace⟩ := lane.trace chosen.hit.run (by omega)
  have := tr.size
  have := B.size
  have bounds := lane.support trace short (by omega)
  exact ⟨y,ρ,f,r,c,G,fit,lo,tr,chosen,trace,tr.starts fit.fits lane chosen trace,
    bounds.2.1,bounds.2.2.1,bounds.2.2.2.1⟩

namespace Recovery
variable (h : Recovery F B W w t origin i x y ρ f r c G)
include h

theorem period : (G.q:Int)=ρ.q := by
  rw [h.trace.period,Int.toNat_of_nonneg (Int.le_of_lt ρ.pos)]

theorem large (wide : y+ρ.q*(40*N.s.C)≤r) : 30*W.C≤G.count R := by
  have := h.onset
  have := h.trace.last
  rw [h.fit.count,←h.period,Int.mul_comm] at wide
  apply h.trace.run.thirty
  apply Int.ofNat_le.mp
  simp only [Int.natCast_add,Int.natCast_mul,show ((40:Nat):Int)=40 by rfl]
  omega

theorem cases :
    (y≤x+P.pad ∧ 30*W.C≤G.count R) ∨
    (y=x ∧ ρ.q≤γ.Q ∧ x+100*B.Ys≤r) ∨
    (y=x+Circuit.threshold S ∧ ρ.q≤γ.Q ∧ B.step<2*((r:Int)-x) ∧
      N.banOrd (((r:Int)-x)/ρ.q)) := by
  cases h.claim.cause with
  | big e w => exact .inl ⟨e,h.large w⟩
  | tiny e a b => exact .inr (.inl ⟨e,a,b⟩)
  | ban e a b c => exact .inr (.inr ⟨e,a,b,c⟩)

end Recovery
end
end GSH.Startup
