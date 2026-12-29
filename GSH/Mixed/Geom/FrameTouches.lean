module

public import GSH.Mixed.Geom.Touches

@[expose] public section

/-! Classification of explicit product and extra marks in a
single emitted frame. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L d : Nat} {T : Action α M V}
  {t u v : Tape α M D d} {f : Frame α M D d} {i j x z : Nat}

open Tape

@[simp] theorem Tape.head_append (u v : Tape α M D d) :
    headAt (u++v)=headAt u+headAt v := by simp [headAt]

@[simp] theorem Tape.head_plain (M D : Type) (d : Nat) (w : Word α) :
    headAt (plain w : Tape α M D d)=w.length := by simp [headAt]

namespace Frame

def Touched (f : Frame α M D d) (x : Nat) : Prop :=
  (x=0 ∧ (f.extra ∨ f.initial≠none)) ∨ (x=f.writing.length ∧ f.terminal≠none)

@[simp] theorem mark_place (p : Option M) (i : Nat) :
    Touches (place p : Tape α M D d) i ↔ i=0 ∧ p≠none := by
  cases p <;> simp [place,Touches]

@[simp] theorem mark_before (f : Frame α M D d) (i : Nat) :
    Touches f.before i ↔ i=0 ∧ (f.extra ∨ f.initial≠none) := by
  unfold before
  split <;> simp_all [opening,Touches,or_iff_left_iff_imp]

theorem mark_emit (f : Frame α M D d) (i : Nat) :
    Touches f.emit i ↔ f.Touched i := by
  have sz : headAt f.before=0 := by simp [headAt]
  simp only [emit,interior,touches_append,mark_before,touches_plain,
    head_append,head_plain,mark_place,sz,Nat.zero_add,closing,Touches]
  simp [Touched]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨j,p,rfl,h⟩
    exact ⟨by omega,h⟩
  · rintro ⟨p,h⟩
    exact ⟨0,by omega,rfl,h⟩

end Frame

theorem Tape.touch_frame (text : t=u++f.emit++v)
    (mark : f.Touched i) : Touches t (headAt u+i) := by
  rw [text]
  exact (((f.mark_emit _).mpr mark).right _).left _

end
end GSH.Mixed.Geom
