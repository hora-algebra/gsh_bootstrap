module

public import GSH.Orbit.Circular

@[expose] public section

/-!
Three exact prescriptions, plus two coarse prescriptions
that apply only when the one-sided reference is distant.
-/
set_option autoImplicit false
namespace GSH.Orbit
open Mix Mix.Period Mix.Runs Mix.Microscopic High
variable {A : Type} {f g h : Line A} {a b p q l r x y z t i c d : Int}

open Mix.Residues
variable {L : Lamp A}

structure Factors (L : Lamp A) where
  u : Int
  v : Int
  w : Int
  F : Int
  P : Int
  product : L.m=u*(v*w)
  c₁ : Coprime u (v*w)
  c₂ : Coprime v w
  f₀ : 0<F
  p₀ : 0<P
  c₃ : Coprime L.m (F*P)
  c₄ : Coprime F P
  c₅ : Coprime (L.m*(F*P)) L.b

namespace Factors
variable (a : Factors L)
def order := L.m*(a.F*a.P)
def total := a.order*L.b

theorem pos : 0<a.order :=
  Int.mul_pos L.pos (Int.mul_pos a.f₀ a.p₀)
theorem big : 0<a.total :=
  Int.mul_pos a.pos L.bp
theorem small : L.m∣a.order := Int.dvd_mul_right ..
theorem pair (a : Factors L) : Coprime L.m L.b := (a.c₅.symm.part a.small).symm
theorem weight : a.F*a.P∣a.order := Int.dvd_mul_left ..
theorem stride : L.b∣a.total := Int.dvd_mul_left ..
theorem base : a.order∣a.total := Int.dvd_mul_right ..
theorem fine : L.m∣a.total := Int.dvd_trans a.small a.base

end Factors

structure Demand (a : Factors L) where
  absolute : Int
  forward : Int
  backward : Int
  far : Int
  prior : Int
  after : Int
  before : Int
  prior_gap : 12*L.b<before

namespace Demand
variable {a : Factors L} (u : Demand a)

def exacts (c z t : Int) :=
  c%a.u=u.absolute%a.u ∧ (t-c)%a.v=u.forward%a.v ∧ (c-z)%a.w=u.backward%a.w

def meets (c z t : Int) :=
  u.exacts c z t ∧ (c+u.after≤t → Carry.Close a.F (t-c) u.far L.k) ∧
    (z+u.before≤c → Carry.Close a.P (c-z) u.prior L.k)

theorem rule :
    ∃ ψ : Int × Int → Int, ∀ c z t, c%L.m=ψ (z,t)%L.m → u.exacts c z t := by
  obtain ⟨ψ,s⟩ := Microscopic.exacts a.c₁ a.c₂ u.absolute u.forward u.backward
  exact ⟨ψ,fun c z t v => s c z t (by rw [←a.product]; exact v)⟩

theorem adjust {y v w : Int} (e : u.exacts c z t) (r : c%L.m=y%L.m)
    (m : w-y=t-c) (n : y-v=c-z) : u.exacts y v w := by
  have d : a.u∣L.m := by rw [a.product];exact Int.dvd_mul_right ..
  exact ⟨(down r.symm d).trans e.1,by rw [m];exact e.2.1,by rw [n];exact e.2.2⟩

theorem rough (z t : Int) :
    ∃ y, ∀ c, c%(a.F*a.P)=y%(a.F*a.P) →
       (t-c)%a.F=u.far%a.F ∧ (c-z)%a.P=u.prior%a.P := by
  obtain ⟨y,e,h⟩ := a.c₄.crt (t-u.far) (u.prior+z)
  refine ⟨y,?_⟩
  intro c v
  have w := (down v (Int.dvd_mul_right _ _)).trans e
  have b := (down v (Int.dvd_mul_left _ _)).trans h
  constructor
  · rw [show u.far=t-(t-u.far) by omega]
    exact congr_sub rfl w
  · rw [show u.prior=u.prior+z-z by omega]
    exact congr_sub b rfl

theorem achieve (z t : Int) : ∃ y, ∀ c, c%a.order=y%a.order → u.meets c z t := by
  obtain ⟨r,s⟩ := u.rough z t
  obtain ⟨ψ,h⟩ := u.rule
  obtain ⟨y,sm,fe⟩ := a.c₃.crt (ψ (z,t)) r
  refine ⟨y,?_⟩
  intro c v
  obtain ⟨f,p⟩ := s c ((down v a.weight).trans fe)
  exact ⟨h c z t ((down v a.small).trans sm),
    fun _ => Microscopic.future_coarse f (by have := L.kp;omega),
    fun _ => Microscopic.past_coarse p (by have := L.kp;omega)⟩

end Demand
end GSH.Orbit

