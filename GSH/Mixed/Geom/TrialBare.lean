module

public import GSH.Mixed.Geom.TrialSeams

@[expose] public section

/-! High offers and nonbulky guards exclude long powers
on every wholly contained subinterval. -/
set_option autoImplicit false
namespace GSH.Mixed.Trial
open GSH.Avoider GSH.Pay
open scoped Classical
noncomputable section

variable {α V I : Type} {g : RawScale} {R : Raw α g}
    {w u z t : Word α} {p q h v : Nat} {a : Region}
    {i : V ⊕ I} {l r : I}

open Geom
variable {K : Control R} {P : Pins K} {J : Book α V I}
  {L H : Cut α} {B Q X : Group α} {d b c n : Nat}

open GSH.High GSH.Mix.Period

theorem bare (away : ∀ A, A∈(R.layout w).barriers → A.bulky →
    A.hi≤b ∨ c≤A.lo) : Bare R w b c (4000*g.base) := by
  intro q f x small least align lo hi stop equal
  have := g.positive
  have := g.thick
  have pos : 0<q := by have := least.1;omega
  have := Nat.le_mul_of_pos_right (4000*g.base) pos
  obtain ⟨F,start,endAt,per,phase,sup⟩ := Run.maximal (R:=R) (Nat.le_add_right _ _) stop
    small least (by simpa using equal)
  obtain ⟨i,copies⟩ := Run.index sup start (by rw [per,phase];exact align)
  have count : 4000*g.base≤F.count R := by
    unfold Run.pos at copies
    change 4000*g.base≤(F.hi-F.start R)/F.q
    rw [Nat.le_div_iff_mul_le sup.positive,per]
    omega
  have bulky : 1000≤R.top (F.count R) := by
    apply Nat.le_of_not_gt
    intro short
    have := R.upper (F.count R)
    have := Nat.mul_le_mul_right g.base (show R.top (F.count R)+2≤4000 by omega)
    omega
  let A : Barrier := ⟨true,F.lo,F.hi⟩
  have member := (R.mem w A).mpr ⟨F.q,F.f,sup,by exact Nat.le_trans (by decide) bulky,
    ⟨fun _ => bulky,fun _ => rfl⟩,by simp [A]⟩
  have disj := away A member rfl
  unfold A at disj
  dsimp only at disj
  omega

theorem high_bare (offer : (R.layout w).Offers (.high p)) :
    Bare R w p (p+20*g.G) (4000*g.base) := bare (fun B mem _ => offer.2 B mem)

end
end GSH.Mixed.Trial
