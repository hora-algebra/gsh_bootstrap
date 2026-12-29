module

public import GSH.GuardBook.Targets

@[expose] public section

/-!
Tests at an actual terminal. Foreign rights recover a unique
right projection from paired comparison digits. Native rights
at a different phase pass both native tests. These branches
cannot interchange even with the guard error allowed.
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


def diff (g l : Vec (Place A P R I)) : Vec (Place A P R I) :=
  fun j => g j-l j

structure Foreign (s : Scale) (a : A) (w : Vec (Place A P R I)) (o : R) : Prop where
  turn : Mix.Carry.Close s.b (w (.turn a)) s.gap s.r
  first : ∀ t, Mix.Carry.Close s.b (w (.compare a o t)) 0 s.r
  second : ∀ t, o≠t → Mix.Carry.Close s.b (w (.compare a t o)) s.gap s.r
  address : ∀ f, Addresses.Vplus s.step s.r (panel w a f)

structure Native (s : Scale) (a : A) (p : P) (w : Vec (Place A P R I)) : Prop where
  turn : Mix.Carry.Close s.b (w (.turn a)) 0 s.r
  aligned : Mix.Carry.Close s.b (w (.check a p)) 0 s.r

def TrueSum (s : Scale) (g l r : Vec (Place A P R I)) :=
  ∀ i, Mix.Carry.Close s.b (g i) (l i+r i) s.r

theorem TrueSum.minus (v : TrueSum s g l r) :
    ∀ i, Mix.Carry.Close s.b (diff g l i) (r i) s.r := by
  intro i
  have h := (v i).sub (Mix.Carry.Close.refl (l i) s.b)
  rw [show l i+r i-l i=r i by omega,Int.add_zero] at h
  exact h

theorem apart (s : Scale) (x : Int) :
    ¬(Mix.Carry.Close s.b x 0 s.r ∧ Mix.Carry.Close s.b x s.gap s.r) := by
  rintro ⟨a,b⟩
  have d := b.symm.trans a
  have t := s.width
  have h := Addresses.interior s.bp (a:=s.gap) (r:=s.r+s.r)
    (by unfold Scale.gap Scale.r₂;omega)
    (by unfold Scale.b Scale.step Scale.gap Scale.r₂;omega)
    (Int.le_refl _) s.bp d
  unfold Scale.gap Scale.r₂ at h
  omega

theorem Foreign.unique (h : Foreign s a g o) (v : Foreign s a g t) : o=t :=
  byContradiction (fun e => apart s _ ⟨h.first t,v.second o (Ne.symm e)⟩)

theorem Foreign.exclusive (h : Foreign s a g o) (e : Native s a p g) : False :=
  apart s _ ⟨e.turn,h.turn⟩

theorem foreign_ok (v : TrueSum s g l r) (u : n.Right s r) (e : ¬n.native a) :
    Foreign s a (diff g l) n.right := by
  refine ⟨?_,?_,?_,?_⟩
  · have h := v.minus (.turn a)
    rwa [Key.right_turn u,rad,ite_eq_right e] at h
  · intro t
    have h := v.minus (.compare a n.right t)
    rwa [Key.right_pair u e _] at h
  · intro t f
    have h := v.minus (.compare a t n.right)
    rwa [Key.right_next u e f] at h
  · intro f
    exact ⟨_,Key.right_foreign u e f,v.minus (.key a f)⟩

theorem native_turn (v : TrueSum s g l r) (u : n.Right s r) (e : n.native a) :
    Mix.Carry.Close s.b (diff g l (.turn a)) 0 s.r := by
  have h := v.minus (.turn a)
  rwa [Key.right_turn u,rad,ite_eq_left e] at h

theorem native_ok (v : TrueSum s g l r) (u : n.Right s r) (e : n.native a)
    (off : ¬n.atPhase a p) : Native s a p (diff g l) := by
  refine ⟨native_turn v u e,?_⟩
  have h := v.minus (.check a p)
  rwa [Key.right_phase u off] at h

theorem native_only (v : TrueSum s g l r) (u : n.Right s r) (e : n.native a)
    (o : R) : ¬Foreign s a (diff g l) o :=
  fun h => apart s _ ⟨native_turn v u e,h.turn⟩

end
end GSH.GuardBook

