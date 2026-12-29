module

public import GSH.Rejoin.Joint

@[expose] public section

/-! The ordinary right checks a restriction on the short phase
starting at threshold. It eliminates every near candidate. -/
set_option autoImplicit false
namespace GSH.Rejoin
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j q r k z n : Nat} {F : Almanac T R s C L Y}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P} {t u : Tape A M Y g.d}
    {x y e : Int}
variable {b : Nat}
open GSH.Survey GSH.Startup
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
variable {C₁ : Wiring.Harness C₀ π} {h₀ h₁ : S.tag} {opt : Option S.tag}
  {β x₁ x₂ : Int} {family : High.Family K.n}

variable {b₀ n₂ : Nat} {ha : WellFormed L t} {P₀ : Pins W}
    {ι : Type}

variable {d₁ i' j' q' r' n' a' b' n₁ k₁ k₂ : Nat}
  {w' : Word A} {o' : Run A → Prior → Y} {hb : WellFormed L u}
  {v' : Terminal.Survey A} {c' : Sample A M Y s g}
  {f' : High.Line A} {x' y' z₁ z₂ β' : Int}
variable {e' : Int} {α α' : Int}


namespace Facing
variable (a : Facing F B t i j h₀ β y 0)
include a

theorem point : (j:Int)=i+β := by simpa using a.cut

theorem shortLook (size : Stage F B W) (a₁ : Finding F B t i r q f c) :
    W.coord w b=j → i+probe F B t i≤W.coord w b+g.d ∧ W.coord w b<i+probe F B t i := by
  intro eq
  have := a.width
  have := a.point
  have := size.lag
  have := a₁.location size.interval
  have := a₁.at_probe
  have := scalar F t i
  omega

theorem before (size : Stage F B W) (a₁ : Finding F B t i r q f c) :
    (j:Int)+4*B.Ys≤r := by
  have h := a₁.hit.long
  change _+(5*B.Ys).toNat≤r at h
  have := size.lag
  have := a.point
  have := a.width
  have := a₁.at_probe
  have := scalar F t i
  have := B.size
  omega

theorem separation (size : Stage F B W)
    (a₁ : Finding F B t i r q f c)
    (target : Circuit.Receiver S (F.grid t) j h₀ y)
    (yes : (reply F B t i r c).later=true) :
    B.Clash (reply F B t i r c) a₁.tone (F.grid t) F.P.B i
      (F.zeta t i) r j β 0 y h₀ h₀ none := by
  have := size.interval
  have := B.size
  have := a.before size a₁
  exact ⟨⟨a₁.timed rfl,(a₁.sweep size.toRange a.move).active yes,⟨size.reach,by omega⟩,
    size.step,rfl,a₁.fits.digit _ _,a.width,a.cut,by omega,by omega⟩,
    a.left,target,a₁.vantage size.headroom,a.move,fun _ h => a₁.east yes h.1 h.2,.inl ⟨rfl,rfl⟩⟩

theorem noNear (size : Stage F B W)
    (a₁ : Finding F B t i r q f c)
    (target : Circuit.Receiver S (F.grid t) j h₀ y)
    (ban : B.restriction (line R.letter (letters t)) (plainAt T R t)
      (Circuit.threshold S) j)
    (t₀ : S.tag) (z : Out p M V) (d : Int) :
    ¬B.NearHit (reply F B t i r c) (β+y) t₀ z d := by
  rw [a.sum]
  rintro ⟨s₀,u₀,d₀,p₀,x₀,yes,pass,_⟩
  have k := a.separation size a₁ target yes.live
  apply k.separate yes pass rfl _ size.sizes.large
  intro far
  apply ban a₁.tone f r (Int.le_trans (Int.le_of_eq a₁.shared.count.symm) s₀.small) far
  obtain ⟨word,good⟩ := a₁.begins yes.onset
  have := a.before size a₁
  have := a.point
  have := a.width
  have := S.width_bounds;have := B.high;have := B.wide
  exact ⟨a₁.look.least,by unfold Circuit.threshold;omega,fun _ l h => word _ (by omega) h,
    fun _ l h => good _ (by omega) h,a₁.look.stop⟩

end Facing

end
end GSH.Rejoin
