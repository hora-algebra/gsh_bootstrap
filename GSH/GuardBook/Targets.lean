module

public import GSH.GuardBook.Policy

@[expose] public section

/-!
Digit-level physical consequences of the guard masks.
An actual positive left on A exposes its orientation
through the pinned field. Every tested comparison and
address coordinate is zero on this left. Only the phase
used by that positive has to be zero.
-/
set_option autoImplicit false
namespace GSH.GuardBook
noncomputable section
open Classical
variable {A P R I : Type} {x y z w u v h : Int}
variable {s : Scale} {i : I} {a : A} {p : P} {o : R}
open Pack
variable {m n : Key A P R I} {d l r : Vec (Place A P R I)}
open Mix.Carry
variable {t : R} {g f : Vec (Place A P R I)}


def rad (s : Scale) (m : Key A P R I) (a : A) : Int :=
  if m.native a then 0 else s.gap

abbrev panel (l : Vec (Place A P R I)) (a : A) : Addresses.Block (Name I) :=
  fun f => l (Place.key a f)

namespace Key

theorem left_pair (v : m.Left s l) (n : m.native a) (o t : R) :
    l (.compare a o t)=0 := by
  have h := v (.compare a o t)
  rw [Place.compare,gate,Print.basic,Print.pair,ite_eq_left n] at h
  exact h

theorem left_free (v : m.Left s l) (n : m.native a) (e : m.index=none) :
    ∀ f, panel l a f=0 := by
  intro f
  have h := v (.key a f)
  rw [Place.key,gate,address,ite_eq_left n,e] at h
  exact h

theorem left_owner {j : Name I} (v : m.Left s l) (n : m.native a) (e : m.index=some j) :
    ∀ f, panel l a f=Addresses.loc s.step j f := by
  intro f
  have h := v (.key a f)
  rw [Place.key,gate,address,ite_eq_left n,e] at h
  exact h

theorem left_foreign (v : m.Left s l) (n : ¬m.native a) :
    ∀ f, Addresses.U s.step (panel l a f) := by
  intro f
  have h := v (.key a f)
  rw [Place.key,gate,address,ite_eq_right n] at h
  exact h

theorem left_phase (v : m.Left s l) (n : m.atPhase a p) (e : m.knob=none) :
    l (.check a p)=0 := by
  have h := v (.check a p)
  rw [Place.check,gate,Print.basic,Print.phase,ite_eq_left n,e] at h
  exact h

theorem left_paid {j : Fin 20} (v : m.Left s l) (n : m.atPhase a p) (e : m.knob=some j) :
    l (.check a p)=s.level j := by
  have h := v (.check a p)
  rw [Place.check,gate,Print.basic,Print.phase,ite_eq_left n,e] at h
  exact h

theorem right_turn (u : n.Right s r) (a : A) :
    r (.turn a)=rad s n a := by
  have h := u (.turn a)
  rw [Place.turn,gate,Print.basic,Print.orient] at h
  unfold rad
  split <;> rename_i e
  · rw [ite_eq_left e] at h;exact h
  · rw [ite_eq_right e] at h;exact h

theorem right_pair (u : n.Right s r) (h : ¬n.native a) (o : R) :
    r (.compare a n.right o)=0 := by
  have t := u (.compare a n.right o)
  rw [Place.compare,gate,Print.basic,Print.pair,ite_eq_right h,ite_eq_left rfl] at t
  exact t

theorem right_next (u : n.Right s r) (h : ¬n.native a) (e : n.right≠o) :
    r (.compare a o n.right)=s.gap := by
  have t := u (.compare a o n.right)
  rw [Place.compare,gate,Print.basic,Print.pair,ite_eq_right h,ite_eq_right e,ite_eq_left rfl] at t
  exact t

theorem right_phase (u : n.Right s r) (v : ¬n.atPhase a p) : r (.check a p)=0 := by
  have t := u (.check a p)
  rw [Place.check,gate,Print.basic,Print.phase,ite_eq_right v] at t
  exact t

theorem right_foreign (u : n.Right s r) (v : ¬n.native a) :
    ∀ f, Addresses.V s.step (panel r a f) := by
  intro f
  have h := u (.key a f)
  rw [Place.key,gate,address,ite_eq_right v] at h
  exact h

end Key

end
end GSH.GuardBook

