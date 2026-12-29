module

public import GSH.Return.Decision
public import GSH.Mixed.Geom.DeepMemory
public import GSH.Mixed.Geom.Fulfilled

@[expose] public section

/-! The information furnished by each high offer, prior to
changing either side of its projected word. -/
set_option autoImplicit false
namespace GSH.Delivery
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


open Rejoin Terminal.Circuit Wiring CountClock
variable {ℓ₀ ℓ₁ tail₀ tail₁ pad₀ pad₁ m₀ m₁ : Int} {v₀ v₁ v₂ : N.Arm} {a₂ a₃ a₄ : H}

open Necklaces
variable {G₀ : Run A} {later₀ : Int} {θ : Nat}

variable {σ : Pitch π} {ω : Int}
open Departing Boundary
variable {m p₁ x₀ k₀ : Nat}

variable {slack x₃ k₃ : Nat}
open GSH.Sites
variable {role : Physical.Role K.n} {display : Int → Prop}
open PowerTrials
open Rightward HighPair
open GSH.Return GSH.Across
variable {window origin target costs : Nat} {assign : S.tag → Int → Int → Z}
   {slot : Fin l₀} {name : Dispatch.Call p M V} {seat : Seated W F B}
   {top₀ : Int} {w'' : Word A}

theorem past_key (lane : InLane (F.actual t ha) W w o window origin i)
    (flight : Geom.Flight P₀ w s origin a)
    (size : Fits F B) (span : nearSpan S i (W.coord w a)) :
    Boundary.Key W w a := by
  obtain ⟨k,z,l,r⟩ := lane.sweep (x:=100*s.R) (Nat.le_refl _)
  have := lane.position flight
  have := flight.margin
  have := size.width;have := F.space.facts
  unfold nearSpan at span
  exact ⟨s,k,z.align,z.key,by omega,by omega⟩

theorem relative (R : Raw A g) (t : Tape A M Y g.d) (i j : Nat) :
    shift (fromGap R.letter t i) (j-i:Int)=fromGap R.letter t j := by
  funext z
  unfold fromGap shift
  congr 1
  omega

theorem reads (bid : S.Far key veto display (line R.letter (letters t)) i
    β' mc role h₀ β (j-i:Int) y) (h : High.Line A)
    (eq : Same 0 (30*S.F.N) (fromGap R.letter t j) h) :
    S.G.right h₀ h y := by
  rw [←relative R t i j] at eq
  exact (bid.east h eq).1

theorem visible (bid : S.Far key veto display (line R.letter (letters t)) i
    β' mc .positive h₀ β (j-i:Int) y) : Visible S h₀ β :=
  ⟨⟨bid.west.1,_,(reads bid _ (fun _ _ _ => rfl)).1⟩,bid.kind⟩

theorem admitRight (fit : Fits F B) (ok : F.highOK S t i)
    (bid : S.Far key veto display (line R.letter (letters t)) i
      (F.zeta t i) mc role h₀ β (j-i:Int) y)
    (pos : (j:Int)=i+β+e*B.step) (move : Spins F B t i e) :
    Circuit.Receiver S (F.grid t) j h₀ y :=
  Facing.receives ⟨bid.west.1,bid.sum,pos,move⟩ fit ok
    (reads bid _ (fun _ _ _ => rfl)).1 bid.forced

theorem naturalRight (fit : Fits F B) (ok : F.highOK S t i)
    (bid : S.Far key veto display (line R.letter (letters t)) i
      (F.zeta t i) mc role h₀ (j-i:Int) (j-i:Int) y) :
    Circuit.Receiver S (F.grid t) j h₀ y :=
  admitRight fit ok bid (e:=0) (by simp;omega) (still F B t i)
end
end GSH.Delivery
