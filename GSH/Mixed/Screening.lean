module

public import GSH.Mixed.Fallback

@[expose] public section

/-!
A supplementary signed test can reject new launches without
altering the clock, the installed request or any pre-existing
comparison. Its value is required only once the launching
column has become observable.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Mixed.PacketSpec GSH.Dispatch Journal
variable {T : Action α M V} {R : Raw α g} {C : Code α M}
    {F : Almanac T R s C L D} {q i j k r m : Nat}
    {t u : Tape α M D g.d} {w v : Journal α M D g.d}
    {H E : Type} {p : Param} {K : Dispatch.Service T p}
    {P : Pinning.Config E K.n K.τ}
    {S : Station K P} {B : Board K H D g.d}
    {o : Ticket p M V}

structure Screening (F : Almanac T R s C L D) (m : Nat) where
  pass : Journal α M D g.d → Nat → Nat → Prop
  finite : Arc pass
  stable : ∀ {r w v q i}, CommonSite F r w v q → r≤i →
    block (F.changed w) i + m≤block (F.changed w) q →
    pass w r i → pass v r i

namespace Screening
variable (s₀ : Screening F m) (w : Journal α M D g.d)
    (A : Shots (Symbol α M D g.d) p M V)
  {x y z : Tape α M D g.d} {a : Nat}

def passAt (t : Tape α M D g.d) : Nat → Prop
  | 0 => True
  | i+1 => s₀.pass (attach w t) (headAt w) (point w t i)

theorem pos : Pos (fun t i => s₀.passAt w t (i+1)) := by
  simpa only [passAt,point,show ∀ t : Tape α M D g.d, gap t 0=0 from fun _ => rfl,Nat.add_zero] using (s₀.finite.onSuffix w).initial

def test (t : Tape α M D g.d) (i a : Nat) :=
  if s₀.passAt w t i then A.draw t i a else none

theorem test_eq :
    s₀.test w A x i a=some o ↔ s₀.passAt w x i ∧ A.draw x i a=some o := by
  unfold test
  split <;> simp_all

def filter : Shots (Symbol α M D g.d) p M V where
  draw := s₀.test w A
  fresh := (s₀.pos w).left.two A.fresh (fun e v => if e then v else none)
  installed := by
    apply A.installed.congr
    intro t a _
    unfold test
    exact (ite_eq_left (show s₀.passAt w t 0 from True.intro)).symm
  order h := A.order ((s₀.test_eq w A).mp h).2
  unique h k := A.unique ((s₀.test_eq w A).mp h).2 ((s₀.test_eq w A).mp k).2

variable {w A}

theorem causal (k : A.Causal F w m) : (s₀.filter w A).Causal F w m := by
  intro x y z i a o h e due yes normal
  obtain ⟨good,act⟩ := (s₀.test_eq w A).mp yes
  refine (s₀.test_eq w A).mpr ⟨?_,k h e due act normal⟩
  cases i with
  | zero => exact trivial
  | succ i =>
    have l : i≤x.length := by
      have x₁ := A.order act
      have x₂ := normal.2.2.1
      have low : a≤x.length := Nat.le_of_not_gt fun no =>
        (Nat.not_le_of_gt x₂) (point_order w (x++y) (Nat.le_of_lt no))
      omega
    have old := due.resolve_left (Nat.succ_ne_zero i)
    rw [Nat.add_sub_cancel,cut] at old
    rw [passAt,point_common w l z y]
    exact s₀.stable h (bounds w _ _).1 old good

end Screening
end
end GSH.Mixed.Cold
