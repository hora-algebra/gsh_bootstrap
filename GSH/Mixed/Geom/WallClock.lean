module

public import GSH.Mixed.Geom.LaterSites

@[expose] public section

set_option autoImplicit false
namespace GSH.Boundary
open GSH.Mixed GSH.Mixed.Cold GSH.Avoider GSH.Recall GSH.Mixed.Geom Geom.Tape
open scoped Classical
noncomputable section

variable {α M V D : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {t u v w l r l' r' : Geom.Tape α M D g.d} {a b i j k n m p q z : Nat}
  {F : Almanac T R s C L D} {f : Frame α M D g.d}

variable {x y i' j' z' : Nat}


namespace Suffix
variable (h : Suffix F t u x y)
include h

theorem meets (eq : i+y=i'+x) (pos : x+s.δ+200*s.R≤i) :
    (F.line t).site i=(F.line u).site i' := by
  have e : (F.line t).site (x+(i-x))=(F.line u).site (y+(i-x)) :=
    h.shield.site (by omega)
  rwa [show x+(i-x)=i by omega,show y+(i-x)=i' by omega] at e

theorem pick (eq : i+y=i'+x) (pos : x+2*s.δ≤i) :
    (F.line t).pick i+y=(F.line u).pick i'+x := by
  have := F.space.large
  have e : ((F.line t).suffix x).pick (i-x)=((F.line u).suffix y).pick (i-x) :=
    h.shield.pick (t:=i-x) (by omega)
  rw [show i=x+(i-x) by omega,show i'=y+(i-x) by omega,Line.pick_suffix h.shield.left,
    Line.pick_suffix h.shield.right,e]
  omega

theorem ticks (eq : i+y=i'+x) (pos : x+2*s.δ≤i) :
    (F.line t).tick s.δ i=(F.line u).tick s.δ i' := by
  have m := h.pick eq pos
  have n : (F.line t).bound+y=(F.line u).bound+x := h.shield.stop
  unfold Line.tick
  split <;> split <;> omega

theorem cost (eq : i+y=i'+x) (eq' : j+y=j'+x)
    (pos : x+2*s.δ≤i) (order : i≤j) :
    (F.line t).clock s.δ j+(F.line u).clock s.δ i'=
    (F.line u).clock s.δ j'+(F.line t).clock s.δ i := by
  induction order generalizing j' with
  | refl => rw [show j'=i' by omega];omega
  | @step j low ih =>
    have lo : i≤j := low
    have old := ih (j':=j'-1) (by omega)
    have rate := h.ticks (i:=j) (i':=j'-1) (by omega) (by omega)
    rw [Line.clock_succ,show j'=j'-1+1 by omega,Line.clock_succ]
    omega

theorem discrepancy (eq : i+y=i'+x) (pos : x≤i) :
    (F.line t).clock s.δ i+(F.line u).clock s.δ y≤
    (F.line u).clock s.δ i'+(F.line t).clock s.δ x+2*s.δ := by
  by_cases later : x+2*s.δ≤i
  · have := h.cost (i:=x+2*s.δ) (i':=y+2*s.δ) (by omega) eq (Nat.le_refl _) later
    have := (F.line t).at_most s.δ (Nat.le_add_right x (2*s.δ))
    have := (F.line u).ordered s.δ (Nat.le_add_right y (2*s.δ))
    omega
  have := (F.line t).at_most s.δ pos
  have := (F.line u).ordered s.δ (show y≤i' by omega)
  omega


end Suffix
end
end GSH.Boundary
