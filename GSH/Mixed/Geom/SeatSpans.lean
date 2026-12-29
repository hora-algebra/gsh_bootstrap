module

public import GSH.Mixed.Geom.BitAvailability

@[expose] public section

/-! All displaced replacements have a common pure interval.
Ordinary and standby spares fit the initial finite neighborhood. -/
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

open Incidence
variable {Aux : Type}
    {F₀ : Almanac T R s C L (Record D M V b Aux)}
    {t₀ : Program A M V D b Aux g.d} {o₀ : Run A → Prior → Record D M V b Aux}
    {p₀ : WellFormed L t₀} {span₀ : Nat → Prop} {name : Dispatch.Call p M V}
    {slot : Fin l₀} {z₀ k₀ : Int} {role : Physical.Role K.n} {assign : S.tag → Int → Int → Z}


theorem margin_ok (pad : (W.τ₀:Int)*W.Q₀≤P.pad) :
    (seamMargin W:Int)≤10000*P.pad := by
  have lo := W.early
  have hi := Nat.mul_le_mul_right W.Q₀
    (show W.τ₀+400≤10000*W.τ₀ by omega)
  rw [Nat.mul_assoc] at hi
  have endpt := Int.ofNat_le.mpr hi
  rw [Int.natCast_mul (n:=10000),Int.natCast_mul (n:=W.τ₀)] at endpt
  exact Int.le_trans endpt (Int.mul_le_mul_of_nonneg_left pad (by decide))

def nearSpan (S : Dispatch.Station K P) (i c : Nat) :=
  i≤c ∧ c≤i+S.F.N.toNat

def deepSpan (s : GSH.Sites.Scale) (y : Int) (r c : Nat) :=
  y.toNat≤c+300*s.R ∧ c+500*s.R≤r

theorem nearSpan.of_left (west : S.F.L tag (e-i)) : nearSpan S i e.toNat := by
  have l : 0<e-i ∧ 1000*(e-i)<S.F.N := S.B.leftShort west
  exact ⟨by omega,by omega⟩

theorem Landing.low (land : Landing F B W w t origin i y ρ f r G) :
    GSH.Sites.Low s (observed T R t) y.toNat r := by
  have := land.early
  have := ρ.size
  have := ρ.pos
  have := land.fit.fits.scale
  have := B.wide
  have spell := land.spell
  rw [show y=(y.toNat:Int) by omega] at spell
  have real : Periods.Broken T R t y.toNat r ρ.q.toNat f :=
    reading spell (by omega) (by omega) (by omega)
  exact real.run.low F.space.align

theorem Landing.span (land : Landing F B W w t origin i y ρ f r G)
    (big : 100*(s.R:Int)≤B.Ys) : deepSpan s y r i := by
  have := land.early
  have := land.near
  have := land.spell.long
  have := land.fit.fits.gate
  exact ⟨by omega,by omega⟩

theorem Landing.hit (land : Landing F B W w t origin i y ρ f r G)
    (big : 100*(s.R:Int)≤B.Ys)
    (spare : B.Lifted C₁ (line R.letter (letters t)) (plainAt T R t)
      ρ f i z₀ r (basePoint R G origin i) (G.count R) name display assign slot e) :
    deepSpan s y r e.toNat := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,move,_⟩ := spare
  have := move.far
  have := (land.span big).1
  exact ⟨by omega,by omega⟩

end
end GSH.Startup
