module

public import GSH.Wake.Berth

@[expose] public section

/-!
The governing history length is in letters. In particular
the right name carries its displacement in copies, while the
bound for the restored state uses that many whole periods.
-/
set_option autoImplicit false
namespace GSH.Fixture
noncomputable section
open Mixed Mixed.Geom Avoider

variable {A M V D : Type} {g : RawScale} {R : Raw A g} {K : Control R}
    {a b i j d : Nat} {F G H : Run A} {u v : Word A} {p q : Geom.Prior}
    {T : Action A M V}
    {l r l' r' : List (Run A)}
    {t t' : Geom.Tape A M D g.d}
    {y y' : Run A → Geom.Prior → D}
    {U : Panel K u T t} {V₁ : Panel K v T t'}


namespace Slice
variable {L : Nat} (a : Slice K u F) (T : Action A M V)
    (y : Run A → Geom.Prior → D)

def shift : Fin (3*g.d+1) :=
  Geom.clamp (3*g.d) ((displacement K F u a.prior).val*F.q)

theorem distance : F.output K u a.prior+a.shift.val=F.stop R := by
  unfold shift
  rw [displacement_eq a.ready,Geom.clamp_ok (show
      (F.count R-(F.plan K u a.prior).v K)*F.q≤3*g.d from a.ready.good.v_trim)]
  have t := displacement_position a.ready
  rw [displacement_eq a.ready] at t
  exact t.symm

theorem shift_eq :
    a.shift=(F.frame K u a.prior T (y F a.prior)).endTrim := by
  rw [shift,displacement_eq a.ready]
  rfl

theorem left_well (small : L≤80*g.base) :
    Tape.WellFormed L (a.left T y) := by
  have good := K.run_valid u
  rw [a.split] at good
  exact (good.split.1.interval_syntax T y).shorter small

theorem right_well (small : L≤80*g.base) :
    Tape.WellFormed L (a.right T y) := by
  have good := K.run_valid u
  rw [a.split] at good
  exact (good.split.2.rest.interval_syntax T y).shorter small

end Slice
end
end GSH.Fixture

