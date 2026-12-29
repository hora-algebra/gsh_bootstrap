module

public import GSH.Relocation.Strip
public import GSH.Beacon.Witness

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

open Beacon

theorem inside {x : Nat} {P : Recall.Line} {δ : Nat}
    (start : (P.clock δ n)+(k+200)*δ≤P.clock δ i)
    (endAt : P.clock δ i+(k+200)*δ<P.clock δ x) (pos : 0<δ)
    (near : distance (P.clock δ i) (P.clock δ (j-100*δ)) (k*δ)) :
    n+2*δ≤j-100*δ ∧ j<x := by
  rw [Nat.add_mul] at start endAt
  obtain ⟨a,b⟩ := near
  constructor
  · apply Nat.le_of_not_gt
    intro no
    have := P.ordered δ (Nat.le_of_lt no)
    have := P.at_most δ (Nat.le_add_right n (2*δ))
    omega
  apply Nat.lt_of_not_ge
  intro no
  have := P.ordered δ no
  have := P.at_most δ (Nat.sub_le j (100*δ))
  omega

variable {x x' : Nat}
namespace Strip
variable (e : Strip F t v u n m i i' x x' k)
include e

theorem beyond : i<x := by
  have := e.far
  exact Nat.lt_of_not_ge fun h => by have := (F.line t).ordered s.δ h;omega

theorem rate (eq : j+m=j'+n) (left : n+2*s.δ≤j) (right : j≤x) :
    (F.line t).clock s.δ j + (F.line u).clock s.δ i' =
    (F.line u).clock s.δ j'+(F.line t).clock s.δ i := by
  rw [e.exposed.clock e.atSite right,e.exposed.clock e.atSite (Nat.le_of_lt e.beyond)]
  rcases Nat.le_total i j with h|h
  · exact e.late.cost e.pos eq e.size h
  have := e.late.cost eq e.pos left h
  omega

theorem money (eq : j+m=j'+n) (left : n+2*s.δ≤j-100*s.δ) (right : j≤x) (z : Nat) :
    distance ((F.line t).clock s.δ i) ((F.line t).clock s.δ (j-100*s.δ)) z ↔
    distance ((F.line u).clock s.δ i') ((F.line u).clock s.δ (j'-100*s.δ)) z := by
  have := F.space.facts
  have := e.rate (j:=j-100*s.δ) (j':=j'-100*s.δ) (by omega) left (by omega)
  unfold distance
  omega

end Strip

end
end GSH.Relocation
