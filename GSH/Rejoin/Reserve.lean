module

public import GSH.Rejoin.Ordinary

@[expose] public section

/-! The same physical effect for the other three angular families.
The key that indexes construction is erased in the two arm checks. -/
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
variable {b a : Nat}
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


variable {G : Board K H Y g.d} {φ : H → H} {goal : Call p M V}

open Assimilation
variable {veto : Int → Prop} {key key' : P.J}
variable {mc mc' : Int}


open PowerTrials
variable {role : Physical.Role K.n} {display : Int → Prop}


theorem Eastward
    (offer : S.Far key veto display (line R.letter (letters t)) i
      (F.zeta t i) mc role h₀ β (j-i:Int) y) :
    PowerTrials.East (S.X.atKey key) S.B h₀ y mc (fromGap R.letter t j) := by
  refine offer.east _ ?_
  change Same _ _ (shift (fromGap R.letter t i) (j-i:Int)) _
  rw [fromGap_move]
  exact fun _ _ _ => rfl

theorem reserve (laws : Laws T) (joint : Joined F S t u i i' j j')
    (offer : S.Far key veto display (line R.letter (letters t)) i
      (F.zeta t i) mc role h₀ β (j-i:Int) y)
    (left : West (S.X.atKey key) S.B h₀ β' (j'-i':Int) mc
      (cut (fromGap R.letter u i') 0 (j'-i':Int)))
    (sum : β'+y=F.zeta u i') :
    Accepts F S G t u i i' (S.read h₀) := by
  intro φ read
  exact joint.extra laws offer.west left (Eastward offer) (Eastward offer)
    offer.sum sum read

theorem toward (fit : Fits F B) (ok : F.highOK S t i)
    (offer : S.Far key veto display (line R.letter (letters t)) i
      (F.zeta t i) mc role h₀ β (j-i:Int) y)
    (place : (j:Int)=i+β+e*B.step) (move : Spins F B t i e) :
    Circuit.Receiver S (F.grid t) j h₀ y := by
  have a : Facing F B t i j h₀ β y e := ⟨offer.west.1,offer.sum,place,move⟩
  exact a.receives fit ok (Eastward offer).1.1 offer.forced

theorem commonKey
    (left : West (S.X.atKey key) S.B h₀ β' (j'-i':Int) mc
      (cut (fromGap R.letter u i') 0 (j'-i':Int))) (key' : P.J) :
    West (S.X.atKey key') S.B h₀ β' (j'-i':Int) mc
      (cut (fromGap R.letter u i') 0 (j'-i':Int)) := left

end
end GSH.Rejoin
