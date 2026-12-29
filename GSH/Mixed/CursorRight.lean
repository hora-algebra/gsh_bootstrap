module

public import GSH.Mixed.CursorLeft

@[expose] public section

/-! When the incoming scalar is supplied inside the current
segment, crop both pulses to the common history. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider
open scoped Classical
noncomputable section
variable {α M V D I : Type} {d q : Nat} {a : α}
    {Q : Inquiry (Symbol α M D d) I V} {read : Q.Reader} {T : Action α M V}
    {b : V} {t t' x x' y y' u v e : Tape α M D d}

theorem Canonical.zero_head (h : Canonical x) (k : headAt x=0) : x=[] := by
  have z := Canonical.counted.mpr h
  rw [k,index_zero] at z
  exact List.eq_nil_of_length_eq_zero z.symm

namespace PrefixPair
variable (h : PrefixPair a q t x u t' y v)
include h

theorem replay_right (test : Q.Tests) (laws : Laws T)
    (first : Pulse Q T t x b) (second : Pulse Q T t' y b)
    (before : headAt t≤headAt e) (p₀ : t++x=e++x') (p₁ : t'++y=e++y') (z : V) :
    (read.pass T (read.C.act e,z) x').2=(read.pass T (read.C.act e,z) y').2 := by
  obtain ⟨x₀,f,p⟩ := h.base.before before p₀.symm
  obtain ⟨y₀,f',p'⟩ := h.base'.before (h.same ▸ before) p₁.symm
  have u₀ : Canonical x' := Canonical.peel (p ▸ h.arg : Canonical (x₀++x'))
  have u₁ : Canonical y' := Canonical.peel (p' ▸ h.arg' : Canonical (y₀++y'))
  have eq := h.finish
  have len := h.upto
  rw [p₀,p₁,head_advance,head_advance] at eq
  rw [p₀,head_advance] at len
  by_cases k : headAt x'=0
  · rw [u₀.zero_head k,u₁.zero_head (by omega)]
  have nx : x'≠[] := by rintro rfl;exact k rfl
  have ny : y'≠[] := by rintro rfl;exact k (Nat.add_left_cancel eq)
  have c := h.smooth
  rw [p₀,p₁,List.append_assoc,List.append_assoc] at c
  have same := Smooth.initial_prod laws u₀ u₁ (Nat.add_left_cancel eq) (by omega) c.strip
  rw [p] at first;rw [p'] at second
  have lt : Pulse Q T e x' b := f.symm ▸ first.tail nx
  have rt : Pulse Q T e y' b := f'.symm ▸ second.tail ny
  rw [read.total test laws lt,read.total test laws rt,same]

theorem replay (test : Q.Tests) (laws : Laws T)
    (g : Replay T read t t') (first : Pulse Q T t x b) (second : Pulse Q T t' y b) :
    Replay T read (t++x) (t'++y) := by
  intro e x' y' p₀ p₁ z
  rcases Nat.lt_or_ge (headAt e) (headAt t) with i|i
  · exact h.replay_left test laws g first second i p₀ p₁ z
  exact h.replay_right test laws first second i p₀ p₁ z

end PrefixPair

end
end GSH.Mixed.Cold
