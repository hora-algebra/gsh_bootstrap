module

public import GSH.Relocation.Prices
public import GSH.Lanes.Chosen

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
namespace Strip
variable (e : Strip F t v u n m i i' x x' k)
include e
theorem inRange (lo : i'≤j') (hi : (F.line u).clock s.δ j'≤(F.line u).clock s.δ i'+k*s.δ) :
    move n m j'+m=j'+n ∧ n+2*s.δ≤move n m j' ∧ move n m j'≤x ∧
    (F.line t).clock s.δ (move n m j')+(F.line u).clock s.δ i'=
      (F.line u).clock s.δ j'+(F.line t).clock s.δ i := by
  have last : j'<x' := by
    apply Nat.lt_of_not_ge
    intro bad
    have := (F.line u).ordered s.δ bad
    have a := e.high
    rw [Nat.add_mul] at a
    omega
  have := e.pos
  have := e.endAt
  have := e.size
  refine ⟨?_,?_,?_,e.rate ?_ ?_ ?_⟩ <;> unfold move <;> omega

theorem step (lo : i'≤j') (hi : (F.line u).clock s.δ j'≤(F.line u).clock s.δ i'+k*s.δ) :
    move n m ((F.line u).next j')=(F.line t).next (move n m j') := by
  obtain ⟨eq,early,late,clock⟩ := e.inRange lo hi
  have a := e.far
  rw [Nat.add_mul] at a
  have le : (F.line t).next (move n m j')≤x := by
    apply Nat.le_of_not_gt
    intro bad
    have := (F.line t).ordered s.δ (Nat.le_of_lt bad)
    have := (F.measured _ e.old).cost_high (Nat.lt_of_le_of_lt late e.exposed.live)
    omega
  rw [(e.exposed.next (i:=move n m j') (Or.inl rfl)).eq le]
  have := e.late.next eq early
  unfold move at *
  omega

end Strip

end
end GSH.Relocation
