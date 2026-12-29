module

public import GSH.Mixed.Geom.Aimed

@[expose] public section

/-! The actual availability theorem with literal ownership
of rejected ordinary phases. All spare choices presented to
the second or third branch use this single recovered support. -/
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


theorem Seated.availability (seat : Seated W F B) (size : B.Local)
    (lane : InLane (F.actual t proof) W w o window origin i)
    (high : F.highOK S t i) (clear : cmd.mark=none)
    (clock : Dispatch.Clock D lamp₀) (tune : Pilot.Tune P lamp₀)
    (common : Pilot.Common lamp₀ π.d K.τ B.num)
    (kit : Wiring.Harness C₀ π) (job : Instructions D M V)
    (grid : Grid) (sample : Option (Terminal.Survey A)) :
    ∃ family : High.Family K.n,
      Nonempty (clock.Spares job.requests (line R.letter (letters t)) s.δ π.d γ.m
        (B.Away cmd job.call (line R.letter (letters t)) (plainAt T R t)
          (aliveAt t) grid i (F.zeta t i) family (B.display sample (F.zeta t i)))) ∨
      ∃ y ρ f r G, Landing F B W w t origin i y ρ f r G ∧
        B.Emergency kit clock (line R.letter (letters t)) (plainAt T R t)
          i (F.zeta t i) s.δ family ρ f y r (basePoint R G origin i) (G.count R) := by
  have room := seat.room size lane
  have digit := seat.fits.digit t i
  obtain ⟨family,⟨seats⟩⟩ := B.ordinarySupply size.budget size.halo digit clear clock tune
    room job (plainAt T R t) grid sample
  refine ⟨family,?_⟩
  by_cases fail : ∃ a, ¬B.Open (line R.letter (letters t)) (plainAt T R t)
      (aliveAt t) (seats.spot a)
  · right
    obtain ⟨a,stopped⟩ := fail
    obtain ⟨tag,v,veto,real,_⟩ := seats.taken a
    obtain ⟨y,ρ,f,r,G,mark,u,recourse⟩ :=
      seat.pause size lane high real.2.2.2.2.2.1.1 real.2.1 stopped
    have shape := real.2.2.2.1
    refine ⟨y,ρ,f,r,G,mark,u,shape,?_⟩
    rcases recourse with ⟨hi,cover,fresh⟩|⟨small,spent⟩
    · exact .inl ⟨cover,Circuit.original cover u,hi,fun j variant assign =>
        B.lifted size digit clock common room u hi fresh j variant kit assign⟩
    exact .inr ⟨small,spent,B.stationary size digit clock tune room shape u small spent⟩
  left
  exact ⟨seats.spot,seats.separate,seats.pass,fun a =>
    ⟨seats.taken a,Classical.byContradiction (fun h => fail ⟨a,h⟩)⟩,
    seats.calibrated,seats.centers⟩

end
end GSH.Startup
