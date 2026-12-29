module

public import GSH.Relocation.Witness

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

namespace Witness
variable (e : Witness F₀ log H₀ h i' j' m cut' ζ a₁ c₁ a₂ c₂)
include e

theorem refute (ok : Almanac.permitted L log) (bound : b≤L)
    (visit : Attend (F₀.changed log) i')
    (k : a₂.Own c₂ L (Journal.erase log)) (near : Nearby (F₀.changed log) h i' a₂.output c₂.output)
    (first : (i:Int)=i'+ζ) (last : (j:Int)=j'+ζ) (mid : (cut:Int)=cut'+ζ)
    (view : ∀ r, shown (F₀.line (Journal.erase log)) s.δ h j' r → mark (r+ζ))
    (move : ∀ x y : Int, m≤x → x≤(cut':Int) →
      Next (Compass.ray γ R.letter (Journal.erase log)) x y →
      Next (Compass.ray γ R.letter t₀) (x+ζ) (y+ζ))
    (free : H₀.Clear (B:=γ) (s:=s) (R:=R) Z₀ mark i j cut)
    (space : 10*γ.k<s.δ) :
    ¬ (F₀.pilots (B:=γ) Z₀ h).Qualified (horizon h) log a₂.output := by
  intro yes
  obtain ⟨v,past,next,_⟩ := ((F₀.pilots (B:=γ) Z₀ h).actual (horizon h) ok k).mp yes
  obtain ⟨start,stop⟩ := (F₀.reports (B:=γ) Z₀ h k).mp v
  have seen := e.survey past next
  by_cases y : H₀.later a₁ c₁
  · obtain ⟨s₀,X,w⟩ := free.west
    apply free.late (a₁.item c₁)
    have prior : F₀.Prior h log a₂.output i' := ⟨e.after y,visit,near.left⟩
    have z := e.anchor
    have lt : i'≤j' := by have := z.2.1;omega
    have right := F₀.start_ready k start prior (fun _ u => Bidding.room ok visit prior u lt z.2.2)
    have send := moveOpen first view right
    rw [←e.first.item e.last] at send
    apply D.later w send
      (show H₀.onEast (a₁.item c₁) from ⟨a₁,c₁,e.target,y,fun l g f => seen l g (.inr f),rfl⟩)
    rintro _ ⟨l,g,f,rfl⟩
    exact (seen l g (.inl f)).1 (H₀.order _ _ f y.1)
  by_cases z : H₀.earlier a₁ c₁
  · obtain ⟨s₀,Y,w⟩ := free.east
    apply free.early (a₁.item c₁)
    have later : F₀.Ambient h log c₂.output j' := ⟨_,⟨e.before z,visit,near.right⟩,e.anchor⟩
    have ready := F₀.finish_ready Z₀ k stop later (fun _ =>
      oldGap (actual k).ends.2.1 ok visit (e.before z) (Int.ofNat_le.mpr e.place))
    have send := moveFinish last mid move (e.margin k bound) ready
    rw [←e.first.item e.last] at send
    apply D.earlier w (Int.le_of_lt γ.kp) space send
      (show H₀.onWest (a₁.item c₁) from ⟨a₁,c₁,e.target,z,fun l g f => seen l g (.inl f),rfl⟩)
    rintro _ ⟨l,g,f,rfl⟩
    exact (seen l g (.inr f)).2 (H₀.order _ _ z.2 f)
  exact free.middle ⟨a₁,c₁,e.target,⟨z,y⟩,seen⟩

end Witness

end
end GSH.Relocation
