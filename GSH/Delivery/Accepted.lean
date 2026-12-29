module

public import GSH.Delivery.Permit
public import GSH.Correspond.Fast

@[expose] public section

/-! Data attached to one particular positive offer, including its
two clock arms. The command and the code are fixed before either
an actual splice or a donor continuation is presented. -/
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

structure Accepted (F : Almanac T R s C L Y) (B : Circuit γ C₀ N)
    (C₁ : Harness C₀ π) (W : Control R) (w : Word A) (o : Run A → Prior → Y)
    (t : Tape A M Y g.d) (window origin i a : Nat)
    (x : Int) (ρ : Pitch π) (f : High.Line A) (r : Nat) (G₀ : Run A)
    (name : Dispatch.Call p M V) (assign : S.tag → Int → Int → Z)
    (h₀ : S.tag) (β y e α : Int) (a₂ : H) (v₀ v₂ : N.Arm) : Prop where
  wf : WellFormed L t
  lane : InLane (F.actual t wf) W w o window origin i
  land : Landing F B W w t origin i x ρ f r G₀
  harbor : B.Harbor (line R.letter (letters t)) (plainAt T R t) i ρ f x r
    (basePoint R G₀ origin i) (G₀.count R)
  permit : Periods.Permit S t R i (W.coord w a) G₀.q f
  far : ∃ key veto, S.name key=name ∧
    S.Far key veto (Sheet F B t i) (line R.letter (letters t))
      i (F.zeta t i) (S.F.lev K.n).L .positive h₀ β (W.coord w a-i:Int) y
  allowed : ∃ κ, γ.Q<ρ.q → γ.allowed ρ.q f (W.coord w a) κ
  move : B.Movement C₁ ρ f i (F.zeta t i) (basePoint R G₀ origin i) r
    (G₀.count R) name assign h₀ β (W.coord w a-i:Int) α e a₂ v₀ v₂
  sight : Circuit.Sight (line R.letter (letters t)) (plainAt T R t)
    (W.coord w a) (10*B.Ys) ρ f r

theorem accept (lane : InLane (F.actual t ha) W w o window origin i)
    (land : Landing F B W w t origin i x ρ f r G₀)
    (harbor : B.Harbor (line R.letter (letters t)) (plainAt T R t) i ρ f x r
      (basePoint R G₀ origin i) (G₀.count R))
    (shape : S.Shape (fromGap R.letter t i) (F.zeta t i) family)
    (cover : Circuit.covers S family i x)
    (inner : Circuit.Inner S family (line R.letter (letters t)) f i)
    (hit : B.Lifted C₁ (line R.letter (letters t)) (plainAt T R t) ρ f i (F.zeta t i) r
      (basePoint R G₀ origin i) (G₀.count R) name (Sheet F B t i) assign slot (W.coord w a)) :
    ∃ h₀ β y e α a₂ v₀ v₂, Accepted F B C₁ W w o t window origin i a x ρ f r G₀ name assign h₀ β y e α a₂ v₀ v₂ := by
  obtain ⟨key,h₀,β,y,κ,α,e,a₂,v₀,v₂,veto,value,bid,allow,move,sight⟩ := hit
  have := sight.long;have := B.wide;have := B.size
  refine ⟨h₀,β,y,e,α,a₂,v₀,v₂,ha,lane,land,harbor,?_,⟨key,veto,value,bid⟩,⟨κ,allow⟩,move,sight⟩
  exact authorized land.fit.fits harbor shape cover inner land.pitch.symm (by omega)

namespace Accepted
variable (h : Accepted F B C₁ W w o t window origin i a x ρ f r G₀ name assign h₀ β y e α a₂ v₀ v₂)
include h

theorem command : S.read h₀=name := by
  obtain ⟨_,_,value,bid⟩ := h.far
  exact bid.name.trans value

theorem hit (slot : Fin l₀) :
    B.Lifted C₁ (line R.letter (letters t)) (plainAt T R t) ρ f i (F.zeta t i) r
      (basePoint R G₀ origin i) (G₀.count R) name (Sheet F B t i) assign slot (W.coord w a) := by
  obtain ⟨key,veto,val₀,bid⟩ := h.far
  obtain ⟨κ,allow⟩ := h.allowed
  exact ⟨key,h₀,β,y,κ,α,e,a₂,v₀,v₂,veto,val₀,bid,allow,h.move,h.sight⟩

theorem freedom : Circuit.authorizes C₀ π h₀ := by
  obtain ⟨key,veto,_,bid⟩ := h.far
  exact Circuit.authorization B h.move.toFlight bid.west.1
    (reads bid _ (fun _ _ _ => rfl)).1 bid.sum

theorem low : π.plain h₀=true ∨ v₀.tag=v₂.tag := by
  obtain ⟨_,p⟩ := h.move.supplied
  exact .inr p.offer.same

end Accepted
end
end GSH.Delivery
