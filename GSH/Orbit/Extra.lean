module

public import GSH.Orbit.Interior

@[expose] public section

/-!
Extra positions. The physical class can be chosen before the
concrete trial. All its representatives have the same small
phase, the same product lift, and satisfy both sparse tests.
-/
set_option autoImplicit false
namespace GSH.Orbit
open Mix Mix.Period Mix.Runs Mix.Microscopic High
variable {A : Type} {f g h : Line A} {a b p q l r x y z t i c d : Int}

open Mix.Residues
variable {L : Lamp A} {a : Factors L} {u : Demand a}

variable {τ : Int}

structure Stretch (L : Lamp A) (f g : Line A) (q d l r : Int) : Prop where
  least : Least q g
  size : q≤d
  pure : Same l r f g
  seen : q<L.B → ∃ x, l+L.k≤x ∧ x≤r-L.k ∧ L.definedAt f x

structure Slot (u : Demand a) (f g : Line A) (q d l r τ v k : Int) : Prop where
  use : ∀ c, c%(q*τ)=v%(q*τ) → c%a.total=v%a.total → l≤c-L.k-12*L.b →
    c+q+d+L.k≤r → u.Passes d 0 f c ∧ (L.Q<q → L.allowed q g c k)

namespace Stretch

theorem unmarked (S : Stretch L f g q d l r) (h : q<L.B) (u : Demand a) (τ : Int) :
    ∃ v k, Slot u f g q d l r τ v k := by
  obtain ⟨x,x₀,x₁,z,t,e⟩ := S.seen h
  obtain ⟨b,ok⟩ := u.achieve z t
  obtain ⟨v,val,avoids⟩ := a.c₅.crt b (t-1)
  refine ⟨v,0,⟨?_⟩⟩
  intro c _ eq lo hi
  have := L.kp
  have t₀ := L.bp
  have p := S.least.1
  have d₀ := S.size
  have empty := blank S.least h S.pure
  have now := empty.same e x₀ x₁ (show l+L.k≤c by omega) (by omega)
  have residue : c%L.b=(t-1)%L.b := (down eq a.stride).trans avoids
  have yes : (t-c)%L.b=1 := by
    rw [Int.sub_emod,residue,←Int.sub_emod,show t-(t-1)=1 by omega]
    exact Int.emod_eq_of_lt (by omega) (by have := L.pos;have := L.stride;omega)
  refine ⟨⟨z,t,now,ok c ((down eq a.base).trans val),
    empty.clear (by omega) (by omega),?_,?_⟩,?_⟩
  · intro y m _
    rw [Aligned.next_unique m now.east,yes];omega
  · exact blank_extension S.least h d₀ (fun i b a => S.pure i (by omega) a) (by omega)
  · intro big
    have := L.radius
    have := L.look
    omega

theorem marked (S : Stretch L f g q d l r) (h : L.B≤q) (u : Demand a)
    (large : d≤u.after) (τ : Int) : ∃ v k, Slot u f g q d l r τ v k := by
  obtain ⟨i,z,t,w⟩ := L.seats S.least h
  obtain ⟨ψ,rule⟩ := u.rule
  obtain ⟨v,lo,hi,e⟩ := in_band L.pos i (ψ (z,t))
  obtain ⟨s,m⟩ := w _ lo hi
  obtain ⟨k,ok⟩ : ∃ k, L.Q<q → L.allowed q g v k := by
    by_cases b : L.Q<q
    · obtain ⟨k,p⟩ := m b
      exact ⟨k,fun _ => p⟩
    exact ⟨0,fun a => (b a).elim⟩
  refine ⟨v,k,⟨?_⟩⟩
  intro c eq code west east
  have ph := down eq.symm (Int.dvd_mul_right _ _)
  have sc := s.congr S.least ph
  obtain ⟨both,past,next⟩ := L.selected sc S.least S.size S.pure west east
  have y := sc.fast
  have q₀ := S.size
  have d₀ := u.prior_gap
  have v₀ := sc.shortR
  exact ⟨⟨_,_,⟨past,next⟩,⟨u.adjust (rule _ _ _ e) (down code.symm a.fine)
    (by omega) (by omega),fun e => by omega,fun e => by omega⟩,both⟩,
    fun a => L.allowed_congr ph (ok a)⟩

theorem slot (S : Stretch L f g q d l r) (u : Demand a)
    (large : d≤u.after) (τ : Int) : ∃ v k, Slot u f g q d l r τ v k := by
  by_cases h : q<L.B
  · exact S.unmarked h u τ
  exact S.marked (by omega) u large τ

end Stretch
end GSH.Orbit
