module

public import GSH.Lanes.Justify

@[expose] public section

set_option autoImplicit false
namespace GSH.Lanes
open GSH.Recall GSH.Mixed GSH.Mixed.PacketSpec GSH.Dispatch GSH.Beacon
open scoped Classical
noncomputable section

variable {A B : Line} {I : Type} {p : Param} {F : GSH.Control.Book I}
    {P : Path A} {Q : Path B} {U : Tables p} {C : Catalog p}
    {n m i j k l q z r x y base other δ h d : Nat}
    {D : Intervals l} {post : Option Nat}

/-- Relabel the visits between sender and receiver. Here A is the
actual episode, B the full physical word, and m corresponds to n. -/
def move (n m i : Nat) : Nat := i+n-m

structure Route (P : Path A) (B : Line) (n m j q : Nat) : Prop where
  early : j<q
  through : q≤P.last
  start : m≤P.time j
  live : ∀ k, j≤k → k≤q → move n m (P.time k)<B.bound
  site : ∀ k, j≤k → k≤q → B.site (move n m (P.time k))
  post : ∀ k, j≤k → k≤q → A.post (P.time k) → B.post (move n m (P.time k))
  next : ∀ k, j≤k → k<q → move n m (A.next (P.time k))=B.next (move n m (P.time k))

namespace Route
variable (d₀ : Route P B n m j q)
include d₀

theorem left (lo : j≤k) (hi : k≤q) : m≤P.time k :=
  Nat.le_trans d₀.start (P.order lo (Nat.le_trans hi d₀.through))

def portion : Path B where
  last := q-j
  time i := move n m (P.time (j+i))
  live i h := d₀.live _ (Nat.le_add_right ..) (by have := d₀.early;omega)
  atSite i h := d₀.site _ (Nat.le_add_right ..) (by have := d₀.early;omega)
  general i := P.general (j+i)
  growing i h := by
    rw [←Nat.add_assoc]
    have := d₀.left (k:=j+i) (by omega) (by omega)
    have := P.growing (j+i) (by have := d₀.through;omega)
    unfold move
    omega
  upper i h := by
    rw [←Nat.add_assoc,←d₀.next _ (by omega) (by omega)]
    exact Nat.sub_le_sub_right
      (Nat.add_le_add_right (P.upper _ (by have := d₀.through;omega)) _) _
  complete i h no := by
    rw [←Nat.add_assoc] at no ⊢
    rw [P.complete _ (by have := d₀.through;omega) no,d₀.next _ (by omega) (by omega)]
  floor i := P.floor (j+i)-j
  feasible i h := by
    have := P.feasible (j+i) (by have := d₀.through;have := d₀.early;omega)
    omega
  restrict i h := by
    rw [←Nat.add_assoc]
    exact Nat.sub_le_sub_right (P.restrict _ (by have := d₀.through;omega)) _
  drop i h g := by
    rw [P.drop _ (by have := d₀.through;have := d₀.early;omega) g]
    omega
  recent i a := (P.recent (j+i) a).map (move n m)
  newest i h := by
    rw [P.newest _ (by have := d₀.through;have := d₀.early;omega)]
    rfl
  older i h no a := by
    rw [←Nat.add_assoc] at no ⊢
    rw [P.older _ (by have := d₀.through;omega) no]

theorem at_left : d₀.portion.time 0=move n m (P.time j) := rfl

theorem at_right : d₀.portion.time (q-j)=move n m (P.time q) := by
  change move _ _ (P.time (j+(q-j)))=_
  rw [Nat.add_sub_of_le (Nat.le_of_lt d₀.early)]

end Route

end
end GSH.Lanes
