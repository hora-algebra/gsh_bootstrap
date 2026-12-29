module

public import GSH.Bidding.Rays

@[expose] public section

/-! Exclusion of every nearby owner on the actual journal,
including a pair with the high visit between its endpoints. -/
set_option autoImplicit false
namespace GSH.Bidding
open Mixed Mixed.Cold Mixed.Geom Geom.Tape Mixed.PacketSpec Incidence Beacon
open Avoider Recall Mix.Residues
open scoped Classical
noncomputable section
variable {A M V H Y E Aux : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {U : Tables p} {n b d L : Nat} {D : Ports U n}
    {w v : Journal A M (Record D M V b Aux) g.d} {i j h r q z k : Nat}
    {a c : PortRef A M V D b Aux g.d}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {δ x y u v₀ x' y' : Int}
variable {t : Incidence.Program A M V D b Aux g.d} {l m : PortRef A M V D b Aux g.d}
variable {P Q : Line} {n₀ m₀ : Nat}
variable {source anchor length : Nat} {cut : Int} {vis : Int → Prop}
namespace Screen
variable {H : Screen (Journal.erase w) L}

structure Positioned (H : Screen (Journal.erase w) L)
    (F : Almanac T R s C L (Record D M V b Aux))
    (h source : Nat) : Prop where
  west : ∀ c : PortRef A M V D b Aux g.d, c.Known L (Journal.erase w) →
    H.old c.output → c.output<source
  east : ∀ a : PortRef A M V D b Aux g.d, a.Known L (Journal.erase w) →
    H.new a.output → source<a.output
  around : ∀ a : PortRef A M V D b Aux g.d, a.Known L (Journal.erase w) →
    H.sees a.output → distance (pay F w source) (bill F (Journal.erase w) a.output)
      ((spread h+2000)*s.δ)
  select : ∀ a c, RawSlot L (Journal.erase w) a c →
    distance (pay F w source) (bill F (Journal.erase w) a.output) ((short h-1000)*s.δ) →
    distance (pay F w source) (bill F (Journal.erase w) c.output) ((short h-1000)*s.δ) →
    H.select a.output c.output

namespace Positioned
variable (atp : H.Positioned F h source)
    (memory : Unpaid F w r source (horizon h)) (visit : Attend (F.changed w) source)
    (guard : F.Guarded w source anchor) (forward : (source:Int)≤cut)
include atp memory visit guard forward

theorem enough (e : RawSlot L (Journal.erase w) a c)
    (near : Nearby (F.changed w) h source a.output c.output) :
    H.Staffed F (shown (F.line (Journal.erase w)) s.δ h anchor) (horizon h) h source anchor
      cut a c := by
  obtain ⟨x,y⟩ := NearPay memory.valid e near
  have widen : ∀ {u v}, distance u v ((short h-1000)*s.δ) →
      distance u v ((spread h+2000)*s.δ) := by
    intro u v w
    have := Nat.mul_le_mul_right s.δ (show short h-1000≤spread h+2000 by have := scale h;omega)
    unfold distance at *
    omega
  have left : H.later a c → F.Prior h w a.output source :=
    fun h => ⟨atp.east _ e.ends.1 h.1,visit,near.left⟩
  refine ⟨⟨e,atp.select _ _ e x y⟩,?_,?_,left,?_,?_,?_⟩
  · intro l k v _
    exact memory.weak rfl k e.ends.1 (atp.around _ k v) (widen x)
  · intro l k v _
    exact memory.weak rfl e.ends.2.1 k (widen y) (atp.around _ k v)
  · intro z j prev
    exact room memory.valid visit (left z) prev (by have := guard.2.1;omega) guard.2.2
  · intro z
    exact ⟨_,⟨atp.west _ e.ends.2.1 z.2,visit,near.right⟩,guard⟩
  intro z _
  exact oldGap e.ends.2.1 memory.valid visit (atp.west _ e.ends.2.1 z.2) forward

theorem clear (free : H.Clear (B:=B) (s:=s) (R:=R) Z
      (shown (F.line (Journal.erase w)) s.δ h anchor) source anchor cut)
    (space : 10*B.k<s.δ) (k : a.Own c L (Journal.erase w))
    (near : Nearby (F.changed w) h source a.output c.output) :
    ¬ (F.pilots (B:=B) Z h).Qualified (horizon h) w a.output :=
  (atp.enough memory visit guard forward (actual k) near).decline memory.valid free space k

end Positioned
end Screen
end
end GSH.Bidding
