module

public import GSH.Mixed.Geom.PairedCuts
public import GSH.Mixed.Geom.RoleSigns

@[expose] public section

/-! At a high/high meeting, active outputs retain the same episode
suffix, even if the opening of the first one occurs on the other
side of the two held visits. -/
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

variable {t₁ v₁ u₁ w₁ z₀ z₁ : Program A M V D b Aux g.d}
  {u₂ v₂ t₂ u₃ v₃ t₃ : Program A M V D b Aux g.d}
  {log' : Journal A M (Record D M V b Aux) g.d}
  {i₁ j₁ k₁ q₁ n₁ m₁ i₂ j₂ k₂ q₂ n₂ m₂ a' b' r₁ r₂ r₃ : Nat}
  {f₀ f₁ : Frame A M (Record D M V b Aux) g.d}
  {c₀ c₃ a₃ : PortRef A M V D b Aux g.d}
  {a₁' a₂' c₁' c₂' : PortRef A M V D b Aux g.d}

open GSH.Fixture
def EndsAt (t : Program A M V D b Aux g.d)
    (a : PortRef A M V D b Aux g.d) (v : Program A M V D b Aux g.d) :=
  Finished t a.output a.kind a.data.val.endTrim a.saved v

def EndPair (t u : Program A M V D b Aux g.d)
    (a a' : PortRef A M V D b Aux g.d) :=
  ∃ v, EndsAt t a v ∧ EndsAt u a' v

namespace EndPair

variable (e : EndPair t₀ t₁ a₁ a₂)
include e

theorem symm : EndPair t₁ t₀ a₂ a₁ := by
  obtain ⟨v,h,k⟩ := e
  exact ⟨v,k,h⟩

theorem tail (wf : WellFormed L t₀) (ok : WellFormed L t₁)
    (pos : 0<L) (align : a₁.output+j'=a₂.output+j) :
    RoleTail L t₀ t₁ j j' a₁.output := by
  obtain ⟨v,a,d⟩ := e
  obtain ⟨l⟩ := Finished.display a wf
  obtain ⟨r⟩ := Finished.display d ok
  have right : headAt (r.pre++r.frame.emit)=a₂.output := by
    rw [Cove.width_advance]
    change endAt r.pre r.frame=_
    have := r.place
    unfold endAt headAt width at *
    omega
  have left : headAt (l.pre++l.frame.emit)=a₁.output := by
    rw [Cove.width_advance]
    change endAt l.pre l.frame=_
    have := l.place
    unfold endAt headAt width at *
    omega
  exact ⟨pos,_,_,v,l.eq,r.eq,l.suffix_ok,left,by omega⟩

end EndPair

def EndMap (L : Nat) (t u : Program A M V D b Aux g.d) (i i' j j' : Nat) :=
  ∀ a : PortRef A M V D b Aux g.d, a.Known L t → i≤a.output →
    ∃ a', a'.Known L u ∧ i'<a'.output ∧ MiddleShift a a' j j' ∧ EndPair t u a a'

structure Paired (L : Nat) (t u : Program A M V D b Aux g.d) (i i' j j' : Nat) : Prop where
  pos : 0<L
  old : WellFormed L t
  new : WellFormed L u
  forward : EndMap L t u i i' j j'
  backward : EndMap L u t i' i j' j

theorem Paired.symm (h : Paired L t₀ t₁ i i' j j') :
    Paired L t₁ t₀ i' i j' j :=
  ⟨h.pos,h.new,h.old,h.backward,h.forward⟩

end
end GSH.Relocation

