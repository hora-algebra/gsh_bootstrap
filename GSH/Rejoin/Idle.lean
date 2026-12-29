module

public import GSH.Rejoin.Short

@[expose] public section

/-! Full agreement theorem for the two unshifted extra families. -/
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


open Necklaces

theorem standby (laws : Laws T)
    (size : Stage F B W) (short : L≤80*g.base)
    (l : Environment F B table ν W t i j w b o)
    (l' : Environment F B table ν W u i' j' w' b' o')
    (joint : Joined F S t u i i' j j') (meet : Boundary.Close F t u j j')
    (offer : S.Far key veto display (line R.letter (letters t)) i
      (F.zeta t i) mc role h₀ (j-i:Int) (j-i:Int) y)
    (v : ShortView F B t j h₀ y ρ f x)
    (head : Flag C₀ R t i j h₀) (peer : Flag C₀ R u i' j' h₀)
    (left : West (S.X.atKey key) S.B h₀ (j'-i':Int) (j'-i':Int) mc
      (cut (fromGap R.letter u i') 0 (j'-i':Int))) :
    Settled F S (desk F B table ν) t u i i' j j' (S.read h₀) := by
  have dest := toward size.toFits joint.known.active offer (e:=0)
    (by simp;omega) (still F B t i)
  have seen := receiver meet.toSuffix size.delay dest
  have old := level size.toFits joint.known.active offer.west.1 dest
  have new := level size.toFits joint.other.active left.1 seen
  have eq : Static F B t u i i' j j' h₀ (j-i:Int) (j'-i':Int) y :=
    ⟨joint.known.active,joint.other.active,old,new,dest.1,meet⟩
  apply eq.finish size l l' joint (reserve laws joint offer left new.sum)
  intro q r r' f₁ f₂ c c' a₁
  have check := v.matching size a₁.first old
  exact a₁.backup size short l.lit l'.lit l.seam l'.seam
    (firstLetter joint.tail) (unmarked joint.other) (check.run a₁.first) check.real
    (head.read check.real.small check.phase)
    (a₁.flag peer check.real.small check.phase) _

end
end GSH.Rejoin
