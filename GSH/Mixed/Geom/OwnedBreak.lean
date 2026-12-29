module

public import GSH.Mixed.Geom.Prospects

@[expose] public section

/-! The interruption at a refused ordinary candidate, with
the actual run carried through the selection of the family. -/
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

variable {family : High.Family K.n} {tag : S.tag} {lamp₀ : Orbit.Factors γ}
  {D₀ : Dispatch.Clock D lamp₀} {C₁ : Wiring.Harness C₀ π}
  {C₂ : Type} {cmd : Station.Calls p M V C₂ K.n} {J₀ : Instructions D M V}
  {display : Int → Prop} {screen : Grid} {sample : Option (Terminal.Survey A)}


namespace Recovery
variable (h : Recovery F B W w t origin i x y ρ f r c G)
include h

theorem length (size : B.Local) : y+100*B.Ys≤r := by
  have := size.safe
  have := N.s.cp
  have := B.tower
  have := h.claim.start
  have := h.trial
  have := h.fit.width t i
  cases h.claim.cause with
  | big y long =>
    have e := Int.mul_le_mul_of_nonneg_right (show 1≤ρ.q from ρ.pos)
      (show 0≤40*N.s.C by omega)
    rw [Int.one_mul] at e
    omega
  | tiny eq b c => omega
  | ban eq b c d => omega

theorem landing (size : B.Local) (west : S.F.L tag (x-i))
    (kind : (S.F.info tag).1=.ordinary family) :
    Landing F B W w t origin i y ρ f r G := by
  have := h.claim.early
  have := h.onset
  have k := h.length size
  have b := Circuit.ordinaryStart west kind (show x=i+(x-i:Int) by omega)
  have bounds := S.width_bounds
  have first : y≤i+Circuit.gate S := by
    rcases h.cases with big|tiny|ban
    · have immediate := Circuit.primitive (S:=S) b.2.2 big.1
      unfold Circuit.threshold Circuit.gate at *
      omega
    · unfold Circuit.gate;omega
    · unfold Circuit.gate Circuit.threshold at *;omega
  refine ⟨h.fit,h.claim.early,first,h.claim.sight.atNext (Int.le_refl _) k,
    h.trace.run,?_,h.trace.last,h.trace.period,h.trace.phase⟩
  omega

theorem pause (seat : Seated W F B) (size : B.Local)
    (lane : InLane (F.actual t proof) W w o window origin i)
    (west : S.F.L tag (x-i)) (kind : (S.F.info tag).1=.ordinary family) :
    B.Interruption (line R.letter (letters t)) (plainAt T R t)
      i family ρ f y r (basePoint R G origin i) (G.count R) := by
  refine ⟨(h.landing size west kind).harbor seat lane,?_⟩
  have b := Circuit.ordinaryStart west kind (show x=i+(x-i:Int) by omega)
  rcases h.split seat with long|short
  · exact .inl ⟨long.2.1,⟨Circuit.primitive (S:=S) b.2.2 long.1,fun _ =>
      Int.le_trans long.1 b.2.1⟩,long.2.2.2.1⟩
  refine .inr ⟨short.1,?_⟩
  rcases short.2 with tiny|backup|ban
  · exact .inl tiny
  · exact .inr (.inl backup)
  have := S.width_bounds
  exact .inr (.inr ⟨x,b.1,by omega,ban⟩)

end Recovery
end
end GSH.Startup
