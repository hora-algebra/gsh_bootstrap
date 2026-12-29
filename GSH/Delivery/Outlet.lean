module

public import GSH.Delivery.Inlet

@[expose] public section

/-! The age on the arriving side, including the floor convention at
an unaligned cut, is unchanged in the genuine receiver episode. -/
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

theorem viewAt (h : Departing.Shift F B C₁ t i j ρ q f h₀ β e α ℓ₀ a₂ v₀)
    (size : Stage F B W)
    (look : Circuit.Sight (line R.letter (letters t)) (plainAt T R t) j (10*B.Ys) ρ f r) :
    ∃ c, View F B C₁ t i j ρ r q f c h₀ β e α ℓ₀ a₂ v₀ := by
  obtain ⟨r',c,one⟩ := h.examine size
  have same : r'=r := by
    by_cases early : (r':Int)-j<10*B.Ys
    · exact ((one.brief size look early).1 rfl).elim
    have := ρ.size;have := B.wide;have := B.size
    have := (one.identity size look (by omega)).2.2
    omega
  subst r'
  exact ⟨c,one⟩

namespace Accepted
variable (h : Accepted F B C₁ W w o t window origin i a x ρ f r G₀ name assign h₀ β y e α a₂ v₀ v₂)
include h

theorem raised (seat : Seated W F B) :
    Raised T R B C₁ t (W.coord w a) h₀ ρ f r a₂ v₂ := by
  obtain ⟨_,_,_,bid⟩ := h.far
  have send := h.move.target
  have ends := h.move.finishes
  have := h.move.far
  have := B.wide;have := B.size
  rw [show (i:Int)+(W.coord w a-i:Int)=W.coord w a by omega] at send ends
  refine ⟨bid.kind,h.sight,send,?_,?_⟩
  · rw [←ends]
    exact Circuit.onEdge h.land.nominal
  exact (h.land.right_age seat (by omega)).symm.trans ends

theorem receive (seat : Seated W F B)
    (win : Window F B t u j j) (limit : Limited T R B t j)
    (eq : W.coord w a=j) : Raised T R B C₁ u j h₀ ρ f r a₂ v₂ := by
  have old := h.raised seat
  rw [eq] at old
  have new := old.moved win limit (r':=r) rfl
  rwa [show shift f ((j:Int)-j)=f by funext z;unfold shift;congr 1;omega] at new

theorem panel (size : Stage F B W)
    (ex : Encounter F B table ν P₀ w' o' a b i j u)
    (west : Portage F P₀ w w' o' t u i a j) (flight : Geom.Flight P₀ w s origin a)
    (stamp : Raised T R B C₁ u j h₀ ρ f r a₂ v₂)
    (turn : Shifted P₀ w' a G₀) :
    ∃ c U, WithPanel F B C₁ u i j ρ r G₀.q f c h₀ β e α
      (basePoint R G₀ origin i) a₂ v₀ w' o' P₀ a b U := by
  obtain ⟨_,_,high⟩ := ex.present
  obtain ⟨c,view⟩ := viewAt (h.introAt size west ex.pure) size stamp.sight
  have := h.lane.position flight;have := west.coord
  have := h.land.start;have := h.land.near;have := stamp.sight.long
  refine ⟨c,withPanel view size ex.env.lit high west.raw.clean turn ex.env.seam
    (h.aligned flight west.coord) ?_ (by omega)⟩
  unfold Periods.cutoff
  unfold Circuit.gate at *
  omega

end Accepted
end
end GSH.Delivery
