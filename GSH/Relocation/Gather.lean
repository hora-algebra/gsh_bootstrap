module

public import GSH.Relocation.Posts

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

theorem widen {d₁ d₂ : Nat} (close : Beacon.distance d₁ d₂ ((short h-1000)*s.δ)) :
    Beacon.distance d₁ d₂ ((spread h+2000)*s.δ) := by
  have := Nat.mul_le_mul_right s.δ (show short h-1000≤spread h+2000 by have := Bidding.scale h;omega)
  unfold Beacon.distance at *
  omega

theorem forwardRaw (k : RawSlot L u₀ a₂ c₂) (one : a₁.Known L t₀) (two : c₁.Known L t₀)
    (left : a₂.Shift a₁ m n) (right : c₂.Shift c₁ m n) (pos : 0<L) :
    RawSlot L t₀ a₁ c₁ := by
  rcases k with ⟨_,rfl⟩|mate
  · exact .inl ⟨one,one.same two pos (by have := left.output;have := right.output;omega)⟩
  exact .inr (left.mate right mate one two)

namespace Strip
variable (e : Strip F₀ t₀ v₀ (Journal.erase log) n m i i' x x' (spread h+2000))
include e

theorem gather (axis : Axis F₀ t₀ miss i j)
    (pledge : Unpaid F₀ log r₀ i' (horizon h))
    (k : a₂.Own c₂ L (Journal.erase log)) (near : Nearby (F₀.changed log) h i' a₂.output c₂.output)
    (guard : F₀.Guarded log i' j') (place : i'≤cut') :
    ∃ a₁ c₁, Witness F₀ log (screen F₀ t₀ miss i j h) h i' j' m cut' ((n:Int)-m) a₁ c₁ a₂ c₂ := by
  obtain ⟨ax,ay⟩ := NearPay pledge.valid (actual k) near
  have low : short h-1000≤spread h+2000 := by have := Bidding.scale h;omega
  obtain ⟨_,a₁,p₁,d,ax'⟩ := e.backward (actual k).ends.1 low ax
  obtain ⟨room,c₁,p₂,f,ay'⟩ := e.backward (actual k).ends.2.1 low ay
  have target := forwardRaw (actual k) p₁ p₂ d f F₀.outset
  refine ⟨a₁,c₁,⟨target,axis.include_target p₁ ax',axis.include_target p₂ ay'⟩,
    d.moved,f.moved,?_,?_,?_,guard,place,room⟩
  · intro d₀ p h₀
    obtain ⟨d₁,g,w,b⟩ := e.forward p (axis.seen h₀)
    exact ⟨d₁,g,w.symm.moved,pledge.weak rfl g (actual k).ends.1 b (widen ax),
      pledge.weak rfl (actual k).ends.2.1 g (widen ay) b⟩
  · intro y
    have := y.1.1
    have := e.pos
    have := d.output
    omega
  intro y
  have := y.2.1
  have := e.pos
  have := f.output
  omega

end Strip

end
end GSH.Relocation
