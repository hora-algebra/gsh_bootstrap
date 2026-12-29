module

public import GSH.Relocation.Carries
public import GSH.Mixed.Geom.SignedPorts
public import GSH.Bidding.Excluded

@[expose] public section

set_option autoImplicit false
namespace GSH.Relocation
open GSH.Avoider GSH.Recall GSH.Mixed GSH.Mixed.Geom Geom.Tape GSH.Mixed.Cold
open scoped Classical
noncomputable section

variable {A M V Y : Type} {L : Nat} {g : RawScale} {T : Action A M V}
    {R : Raw A g} {s : GSH.Sites.Scale} {C : Code A M}
    {t u v w l r l' r' : Geom.Tape A M Y g.d} {a b i j k n m p₀ q z : Nat}
    {F : Almanac T R s C L Y} {f : Frame A M Y g.d}
    {i' j' k' q' n' m' fore aft : Nat}

open Dispatch PacketSpec Settling Assimilation Rejoin Incidence
variable {p : Param} {H E : Type}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P}
    {ψ : In p V} {φ : Out p M V} {msg : HName p} {post post' : Option Nat}
    {x x' : Nat} {Aux : Type} {a₀ : Beacon.Tables p} {l₀ : Nat}
    {D : Beacon.Ports a₀ l₀} {F₀ : Almanac T R s C L (Record D M V b Aux)}
    {t₀ v₀ u₀ w₀ : Program A M V D b Aux g.d}
    {G₀ : Board K H (Record D M V b Aux) g.d}
open Bidding Beacon Mix.Microscopic
variable {γ : Orbit.Lamp A} {Z₀ : D.E.Coarse γ.k}
    {a₁ a₂ c₁ c₂ d₀ d₁ : PortRef A M V D b Aux g.d}
    {h r₀ cut cut' : Nat} {δ₀ ζ : Int} {mark mark' : Int → Prop}
    {log : Journal A M (Record D M V b Aux) g.d} {miss : Nat → Prop}
    {H₀ : Bidding.Screen t₀ L} {goal : D.Item}

theorem moveOpen (eq : (i:Int)=i'+ζ) (vis : ∀ x, mark' x → mark (x+ζ))
    (op : D.openReady i' mark' goal) : D.openReady i mark (goal.shift ζ) := by
  unfold Ports.openReady at op ⊢
  simp only [Ports.Item.shift,Target.opening_shift,eq] at *
  cases x₀ : goal.onLeft <;> simp only [x₀] at op ⊢
  case some => rwa [show goal.goal.opening+ζ-((i':Int)+ζ)=goal.goal.opening-i' by omega]
  obtain ⟨x,j,v,g,y⟩ := op
  refine ⟨x+ζ,j,?_,?_,?_⟩
  · exact v.imp (by omega) (vis x)
  · rwa [show goal.goal.opening+ζ-(x+ζ)=goal.goal.opening-x by omega]
  rwa [show goal.goal.opening+ζ-((i':Int)+ζ)=goal.goal.opening-i' by omega]

theorem moveFinish (eq : (j:Int)=j'+ζ) (same : (cut:Int)=cut'+ζ)
    (vis : ∀ x y : Int, m≤x → x≤(cut':Int) → Next mark' x y → Next mark (x+ζ) (y+ζ))
    (lo : (m:Int)≤goal.goal.finish)
    (op : D.finishReady j' cut' s.δ mark' Z₀ goal) :
    D.finishReady j cut s.δ mark Z₀ (goal.shift ζ) := by
  unfold Ports.finishReady at op ⊢
  simp only [Ports.Item.shift,Target.finish_shift,eq,same] at *
  rw [show (j':Int)+ζ-(goal.goal.finish+ζ)=j'-goal.goal.finish by omega]
  cases x₀ : goal.onRight <;> simp only [x₀] at op ⊢
  case some => exact op
  obtain ⟨gap,t,j,nx,y,co,pred⟩ := op
  refine ⟨by omega,t+ζ,j,vis _ _ lo (by omega) nx,?_⟩
  rw [show t+ζ-(goal.goal.finish+ζ)=t-goal.goal.finish by omega]
  exact ⟨y,co,pred⟩

end
end GSH.Relocation
