module

public import GSH.Mixed.Geom.Preview

@[expose] public section

/-! An arrival in raw coordinates remembers both the preceding
output and (only for the extra presence rule) the preceding full
terminal alignment. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.High
open scoped Classical
noncomputable section

structure Prior where
  out : Nat
  last : Option Nat

namespace Prior
def first : Prior := ⟨0,none⟩

def near (p : Prior) (l d : Nat) : Bool :=
  match p.last with
  | none => false
  | some r => decide (l ≤ r+3*d)

def Ready (p : Prior) (l d : Nat) : Prop := p.out ≤ l+2*d

theorem ready_first (l d : Nat) : first.Ready l d := Nat.zero_le _

@[simp] theorem near_first (l d : Nat) : first.near l d = false := rfl

@[simp] theorem near_next (l d r v : Nat) :
    (⟨v,some r⟩ : Prior).near l d ↔ l ≤ r+3*d := decide_eq_true_iff

end Prior

namespace Run
variable {α : Type} {g : RawScale} (A : Run α) (R : Raw α g)

def entry (p : Prior) : Nat := (p.out - A.start R + (A.q-1))/A.q

def input (p : Prior) : Nat := A.pos R (A.entry R p)

variable {A R} {p : Prior} {w : Word α} {L i : Nat}

theorem Yes.entry_le (a : A.Yes R w L) :
    A.entry R p ≤ i ↔ p.out ≤ A.pos R i := by
  have := a.positive
  rw [entry,Nat.div_le_iff_le_mul a.positive]
  unfold pos
  omega

theorem Yes.out_le_input (a : A.Yes R w L) : p.out ≤ A.input R p :=
  a.entry_le.mp (Nat.le_refl _)

theorem Yes.input_le (a : A.Yes R w L) (z : p.out ≤ A.pos R i) :
    A.input R p ≤ A.pos R i := pos_mono (a.entry_le.mpr z)

theorem Yes.first_input (a : A.Yes R w L) (z : p.out ≤ A.start R) :
    A.entry R p = 0 := by
  exact Nat.eq_zero_of_le_zero (a.entry_le.mpr (by simpa only [pos_zero] using z))

theorem Yes.entry_trim (a : A.Yes R w L) (h : p.Ready (A.start R) g.d) :
    A.entry R p * A.q ≤ 3*g.d := by
  have := a.small
  have := Nat.div_mul_le_self (p.out-A.start R + (A.q-1)) A.q
  unfold Prior.Ready at h
  unfold entry
  omega

theorem Yes.entry_bound (a : A.Yes R w L) (h : p.Ready (A.start R) g.d) :
    A.start R ≤ A.input R p ∧ A.input R p ≤ A.start R+3*g.d :=
  ⟨A.pos_start R _, Nat.add_le_add_left (a.entry_trim h) _⟩

theorem Yes.entry_valid (a : A.Yes R w L) (l : 3*g.d ≤ L) (h : p.Ready (A.start R) g.d) :
    A.entry R p ≤ A.count R := by
  have := a.span
  have := a.entry_bound h
  exact a.pos_le.mp (show A.input R p ≤ A.stop R by omega)

theorem Yes.entry_aligned (a : A.Yes R w L) (l : 3*g.d ≤ L) (h : p.Ready (A.start R) g.d) :
    A.Aligned R (A.input R p) := ⟨_,a.entry_valid l h,rfl⟩

theorem Yes.no_cross (a : A.Yes R w L) (z : A.Aligned R i) :
    A.input R p ≤ i ↔ p.out ≤ i := by
  obtain ⟨j,_,rfl⟩ := z
  refine ⟨fun h => Nat.le_trans a.out_le_input h, a.input_le⟩

end Run
end
end GSH.Mixed.Geom
