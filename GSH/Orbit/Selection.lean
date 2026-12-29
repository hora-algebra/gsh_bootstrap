module

public import GSH.Orbit.Orientation

@[expose] public section

/-!
One circular alignment and one packet of permitted offsets.
The two values are computed solely from the circle.
-/
set_option autoImplicit false
namespace GSH.Orbit
open Mix Mix.Period Mix.Runs Mix.Microscopic High
variable {A : Type} {f g h : Line A} {a b p q l r x y z t i c d : Int}

namespace Lamp
variable (L : Lamp A)

open scoped Classical
noncomputable section

def pick (q : Int) (f : Line A) : Int × Int :=
  if e : ∃ h : Int × Int, L.Orientation f q h.1 h.2 then
    Classical.choose e
  else (0,0)

theorem good (u : Least q f) (large : L.Q<q) :
    L.Orientation f q (L.pick q f).1 (L.pick q f).2 := by
  obtain ⟨c,d,e⟩ := L.find u large
  have a : ∃ h : Int × Int, L.Orientation f q h.1 h.2 := ⟨(c,d),e⟩
  rw [pick,dite_eq_left a]
  exact Classical.choose_spec a

def start (q : Int) (f : Line A) := (L.pick q f).1
def step (q : Int) (f : Line A) := (L.pick q (canon f)).2
def raw (q : Nat) (f : Line A) := code L.start q f
def base (q : Int) (f : Line A) := phase L.start q f
def enters (q : Int) (f : Line A) (x : Int) :=
  x%q=L.base q f

theorem range {q : Nat} (f : Line A) (pos : 0<q) : L.raw q f<q :=
  Orbit.range _ _ _ pos

theorem raw_eq {q : Nat} (p : Least q f) :
    (L.raw q f:Int)=L.base q f :=
  code_phase _ p

theorem covariant {q : Nat} (p : Least q f) (z : Int) :
    (L.raw q (shift f z) : Int)%q=((L.raw q f:Int)-z)%q :=
  code_covariance _ p _

theorem step_shift (f : Line A) (q z : Int) :
    L.step q (shift f z)=L.step q f := by
  rw [step,static];rfl

theorem base_shift (p : Least q f) (z : Int) :
    L.base q (shift f z)=(L.base q f-z)%q :=
  covariance _ p _

theorem start_marker (p : Least q f) (large : L.Q<q) (yes : L.enters q f c) :
    L.Orientation f q c (L.step q f) := by
  have on := L.good (canonical p) large
  let u := L.start q (canon f)
  change c%q=(origin f+u)%q at yes
  have eq : shift f (c-u)=canon f := by
    rw [←based]
    funext x
    apply p.2.1.value
    apply Mix.Residues.congr_add _ rfl
    rw [Int.sub_emod,yes,←Int.sub_emod,Int.add_sub_cancel]
  change L.Orientation (canon f) q u (L.step q f) at on
  have native : L.Orientation (shift f (c-u)) q u (L.step q f) := by
    rw [eq];exact on
  have g := native.move
  rwa [Int.sub_add_cancel] at g

def allowed (q : Int) (f : Line A) (x d : Int) :=
  L.enters q f (x-d) ∧ L.step q f≤d ∧ d<L.step q f+L.m

theorem permitted (p : Least q f) (large : L.Q<q) (a : L.allowed q f x d) :
    0<d ∧ d≤12*L.b ∧ L.thick f x ∧
    ∃ z t, L.Seat f q z t x ∧ t+L.k≤x+q := by
  have u := L.start_marker p large a.1
  have b := u.stride
  have := a.2
  obtain ⟨z,t,h⟩ := u.permitted
  obtain ⟨seat,ok,n⟩ := h x (by omega) (by omega)
  exact ⟨by omega,by omega,n,z,t,seat,ok⟩

theorem allowed_shift (p : Least q f) (z : Int) :
    L.allowed q (shift f z) x d ↔ L.allowed q f (z+x) d := by
  unfold allowed enters
  rw [step_shift,base_shift _ p]
  suffices a : (x-d)%q=(L.base q f-z)%q ↔ (z+x-d)%q=L.base q f by rw [a]
  have fixed : L.base q f%q=L.base q f := Int.emod_emod ..
  constructor
  · intro h
    rw [show z+x-d=z+(x-d) by omega,Int.add_emod,h,←Int.add_emod,
      show z+(L.base q f-z)=L.base q f by omega,fixed]
  · intro h
    rw [←h,Int.sub_emod ((z+x-d)%q),Int.emod_emod,←Int.sub_emod,
      show z+x-d-z=x-d by omega]

end
end Lamp
end GSH.Orbit
