module

public import GSH.Relocation.Path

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

open GSH.Lanes
variable {x x' : Nat} {P : Path (F.line u)}
def price (F : Almanac T R s C L Y) (t : Geom.Tape A M Y g.d) (n : Nat) :=
  (F.line t).clock s.δ (n+2*s.δ)

theorem Strip.rateFrom (e : Strip F t v u n m i i' x x' k) :
    (F.line t).clock s.δ i + price F u m=(F.line u).clock s.δ i'+price F t n := by
  unfold price
  have h := e.rate (j:=n+2*s.δ) (j':=m+2*s.δ) (by omega) (Nat.le_refl _)
    (Nat.le_trans e.size (Nat.le_of_lt e.beyond))
  omega

open Beacon Dispatch PacketSpec
variable {p : Param} {I : Type} {U : Tables p} {cat : Catalog p}
    {book : GSH.Control.Book I} {l₀ : Nat} {intervals : Intervals l₀} {post : Option Nat} {h : Nat}

theorem Strip.chosen (e : Strip F t v u n m i (P.time j) x x' k)
    (sel : Chosen (shift cat (price F u m) (price F t n)) U P book intervals s.δ h j q post)
    (wide : Beacon.reach h≤k) (high : 110*p.L.H≤k) (age : p.L.d≤p.L.H) :
    ∃ (Q : Path (F.line t)) (it : Intervals 1),
      Chosen cat U Q book it s.δ h 0 (q-j) (post.map (·-j)) ∧
      Q.time 0=i ∧ Q.time (q-j)+m=P.time q+n ∧
      ((post.map (·-j)).map Q.time=none ↔ post.map P.time=none) := by
  have enough := Nat.mul_le_mul_right s.δ high
  rw [Nat.mul_assoc] at enough
  have upper := sel.selected.band.2
  have times : P.cost s.δ q≤P.cost s.δ j+k*s.δ := by omega
  have path₀ := e.path sel.selected.before sel.live times
  have far : Beacon.reach h*s.δ<P.cost s.δ j := by
    have l := Nat.mul_le_mul_right s.δ wide
    have := F.space.facts
    have early := e.small
    rw [Nat.add_mul] at early
    unfold Path.cost
    omega
  have emit : move n m (P.time j)=i := by
    have := e.pos
    unfold move
    omega
  have start := e.rateFrom
  obtain ⟨eq,_,_,rates⟩ := e.inRange (P.order (Nat.le_of_lt sel.selected.before) sel.live) times
  obtain ⟨it,c⟩ := path₀.chosen sel (F.measured u e.late.new) age far
    (by rw [emit];exact start) (by unfold Path.cost;omega)
  exact ⟨path₀.portion,it,c,path₀.at_left.trans emit,
    by rw [path₀.at_right];exact eq,path₀.code post⟩

end
end GSH.Relocation
