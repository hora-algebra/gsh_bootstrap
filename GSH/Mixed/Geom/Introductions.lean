module

public import GSH.Mixed.Geom.Slots

@[expose] public section

/-! Starting indices for the four high introductions and the U
slot. Positions are absolute in the projected word. All ranks are
one-based at the API boundary, matching GSH.Recall.Line.slot. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.Recall
open Tape
open scoped Classical
noncomputable section
variable {α M V D : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A B : Timeline T R s C L D} {x b c z i p q o m n θ H k r : Nat}
  {u v : Tape α M D g.d} {f : Frame α M D g.d}

namespace Timeline

def offer (A : Timeline T R s C L D) (c θ : Nat) :=
  A.line.pick (GSH.Sites.front s c θ)

def ordinal (A : Timeline T R s C L D) (c θ x : Nat) :=
  A.line.slot s.δ (A.offer c θ) x

structure Arrival (A : Timeline T R s C L D) (p c θ x : Nat) : Prop where
  later : p < A.offer c θ
  visible : A.line.Visible s.δ (A.offer c θ) x
  short : A.cost x ≤ A.cost p+245*s.δ

namespace Arrival
variable (h : A.Arrival p c θ x)
include h

theorem passed : p<x := Nat.lt_of_lt_of_le h.later h.visible.after

theorem live : A.offer c θ < A.stop := Nat.lt_of_le_of_lt h.visible.after h.visible.live

theorem at_site : A.line.site (A.offer c θ) := (search _ _ _).yes h.live

theorem above : GSH.Sites.front s c θ ≤ A.offer c θ := by
  have s : IsFirst A.line.site A.stop (GSH.Sites.front s c θ) (A.offer c θ) := search _ _ _
  have := h.live
  have := s.lower
  omega

theorem bounds :
    1 ≤ A.ordinal c θ x ∧ A.ordinal c θ x ≤ (301*s.δ)/s.g+2 :=
  h.visible.rank_bounds A.metric

theorem unique (k : A.Arrival p c θ z) (e : A.ordinal c θ x = A.ordinal c θ z) :
    x=z := h.visible.unique k.visible e

theorem move {b : Nat} (same : A.offer c θ = A.offer b θ) : A.Arrival p b θ x :=
  ⟨by rw [←same]; exact h.later,by rw [←same]; exact h.visible,h.short⟩

theorem near (clear : A.line.Clear (GSH.Sites.front s c θ) k)
    (l : c ≤ b+k) (u : b ≤ c+k) : A.Arrival p b θ x ∧ A.ordinal c θ x = A.ordinal b θ x := by
  have eq : A.offer c θ=A.offer b θ := GSH.Sites.cleared clear l u
  exact ⟨h.move eq,by rw [ordinal,ordinal,eq]⟩

end Arrival

variable (A)

theorem common_bit (small : 4*(H+k+1) < s.g) (a : Nat) :
    ∃ θ, (θ=0 ∨ θ=s.g/2) ∧ ∀ c, a≤c → c≤a+H →
      A.line.Clear (GSH.Sites.front s c θ) k ∧ A.offer c θ=A.offer a θ := by
  obtain ⟨bit,valid,all⟩ := Line.common_bit A.metric small (a+s.δ+400*s.R)
  refine ⟨bit,valid,?_⟩
  intro c lo hi
  exact all (c+s.δ+400*s.R) (by omega) (by omega)

theorem pure_offer (pure : GSH.Sites.Low s A.observed m n) (bit : θ ≤ s.g) (bit' : i ≤ s.g)
    (l : m ≤ x+300*s.R) (r : x+500*s.R ≤ n)
    (l' : m ≤ c+300*s.R) (r' : c+500*s.R ≤ n) :
    A.offer x θ = A.offer c i :=
  A.ends.common_low A.signals pure bit bit' l r l' r'

theorem pure_clear (pure : GSH.Sites.Low s A.observed m n) (bit : θ ≤ s.g) (small : k ≤ s.R)
    (l : m ≤ c+300*s.R) (r : c+500*s.R ≤ n) :
    A.line.Clear (GSH.Sites.front s c θ) k := by
  have := s.large
  intro i live yes
  unfold GSH.Sites.front
  by_cases early : i+k<c+s.δ+400*s.R+θ
  · exact Or.inl early
  by_cases late : c+s.δ+400*s.R+θ+k<i
  · exact Or.inr late
  exact (A.vacant pure (by omega) (by omega) live yes).elim

theorem high_start (live : A.line.next p < A.stop)
    (earlier : p < GSH.Sites.front s c θ) (later : GSH.Sites.front s c θ ≤ A.line.next p) :
    A.Arrival p c θ (A.line.next p) := by
  obtain ⟨seen,_,_⟩ := Line.next_visible A.metric (Nat.le_of_lt earlier) later live
  have bound : A.cost (A.line.next p) ≤ A.cost p+100*s.δ :=
    A.metric.cost_high (Nat.lt_trans (A.ahead p) live)
  have lower : min (GSH.Sites.front s c θ) A.stop ≤ A.offer c θ := (search _ _ _).lower
  exact ⟨by omega,seen,by omega⟩

theorem near_start (old : A.line.site p) (live : A.line.next p < A.stop) (bit : θ ≤ s.g)
    (lo : p ≤ c+100000001*s.R) (hi : c ≤ p+100000001*s.R) :
    A.Arrival p c θ (A.line.next p) := by
  have := A.metric.steps_long old live
  have := A.space.facts
  have := A.space.large
  have := s.large
  apply A.high_start live <;> unfold GSH.Sites.front <;> omega

theorem ordinary_start (old : A.line.site p) (live : A.line.next p < A.stop) (bit : θ ≤ s.g)
    (lo : p ≤ c+s.R) (hi : c ≤ p+s.R) : A.Arrival p c θ (A.line.next p) :=
  A.near_start old live bit (by omega) (by omega)

theorem deep_start (old : A.line.site p) (live : A.line.next p < A.stop) (bit : θ ≤ s.g)
    (pure : GSH.Sites.Low s A.observed m n)
    (beginAt : m ≤ p+300*s.R) (endAt : p+500*s.R ≤ n)
    (lo : m ≤ c+300*s.R) (hi : c+500*s.R ≤ n) :
    A.Arrival p c θ (A.line.next p) :=
  (A.ordinary_start (c:=p) old live bit (by omega) (by omega)).move
    (A.pure_offer pure bit bit beginAt endAt lo hi)

theorem terminal_start (old : A.line.site p) (live : A.line.next p < A.stop) (bit : θ ≤ s.g)
    (trial : GSH.Sites.Trial s A.observed A.stop p r)
    (enabled : ¬ GSH.Sites.Suppress A.ends r (A.line.next p))
    (earlier : p ≤ c+100000001*s.R) (later : c ≤ r+100000000*s.R) :
    A.Arrival p c θ (A.line.next p) := by
  have := A.space.large
  have := A.space.facts
  exact A.high_start live (by unfold GSH.Sites.front; omega)
    (A.ends.directed A.signals A.space.large ((A.site _).mp old) live trial enabled later bit)

end Timeline
end
end GSH.Mixed.Geom
