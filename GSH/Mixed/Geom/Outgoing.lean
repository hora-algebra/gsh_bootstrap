module

public import GSH.Mixed.Geom.Incoming

@[expose] public section

/-!
The receiving exposure at a high contact. The short arm sees
no long aligned power, and the extra arm has its own bounded
literal phase. Every different phase has a tiny opposite age.
-/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

variable {a b q : Nat} {B : Group α}

def NoPrefix (K : Control R) (w : Word α) (b : Nat) :=
  ∀ (q : Nat) (f : Line α), q ≤ g.d → Least q f →
    b+40*K.C*q ≤ w.length →
    ¬ Same b (b+40*K.C*q : Nat) (line R.letter w) f

theorem NoPrefix.excludes {F : Run α} (no : NoPrefix K w b) (yes : F.Yes R w L)
    (lo : F.lo≤b) : F.hi < b+40*K.C*F.q := by
  apply Nat.lt_of_not_ge
  intro later
  exact no F.q F.f yes.small yes.support.primitive
    (Nat.le_trans later yes.support.right)
    (fun i l r => yes.support.letters i (by omega) (by omega))

inductive Outgoing (K : Control R) (w : Word α) (b : Nat) : Prop where
  | ordinary {m n : Nat} : Bare R w b n m → b+g.d+m*g.d≤n → m≤1502*g.base → Outgoing K w b
  | short : NoPrefix K w b → Outgoing K w b
  | extra {F : Run α} : R.Support w F.lo F.hi F.q F.f → F.lo≤b → b+2*g.d≤F.hi →
      F.hi<b+1502*g.base*F.q → Outgoing K w b

namespace Outgoing
variable (out : Outgoing K w b) (h : B.Good K w) (seam : B.last R=b)
include out h seam

theorem age (pads : 0<B.z) : B.y<1502*g.base := by
  have := K.scales
  have := K.wide
  have := g.positive
  have := h.bounds
  have := h.bulky pads
  have := h.right_length
  have := Nat.le_mul_of_pos_right B.y h.1.positive
  cases out with
  | @ordinary m n bare room small =>
    apply Nat.lt_of_not_ge
    intro huge
    have := h.2
    have := Nat.mul_le_mul_left m h.1.small
    exact bare.aligned h.1 (by omega) (i:=B.x+B.z*g.period) (by omega)
      (Nat.le_of_eq seam.symm) (by rw [B.run.pos_add];unfold Group.last at *;omega)
  | short absent =>
    have := absent.excludes h.1 (by omega)
    have := K.margins
    have := Nat.mul_le_mul_right B.run.q (show 40*K.C≤1502*g.base by omega)
    apply Nat.lt_of_not_ge
    intro big
    have := Nat.mul_le_mul_right B.run.q big
    omega
  | @extra F f lo hi short =>
    by_cases late : b+2*g.d≤B.run.hi
    · have s : F.Yes R w 0 := ⟨f,Nat.zero_le _⟩
      have eq := s.unique h.1 (by omega)
      subst F
      apply Nat.lt_of_not_ge
      intro huge
      have := Nat.mul_le_mul_right B.run.q huge
      omega
    · omega

end Outgoing
end
end GSH.Mixed.Geom
