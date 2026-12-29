module

public import GSH.Avoider.Link

@[expose] public section

/-!
Two orbit points align until both pass the censor site. Hence a
fixed proposed endpoint can be verified, including its entire T
test, without needing the signal at that endpoint.
-/
set_option autoImplicit false
namespace GSH.Avoider.Chart
open scoped Classical
noncomputable section
variable {α M V : Type} {d : Scale} {C F : Chart d M V} {T : Action α M V}
  {t l z b p q x y i j k θ : Nat} {e : Bool} {W : Forecast} {r : Packet}

structure Paired (C F : Chart d M V) (t l z x y : Nat) : Prop where
  small : C.site x
  full : F.site y
  low : l≤x
  high : l+t≤y
  pair : Pair t z x y

def obstruction (C : Chart d M V) (θ : Nat) (e : Bool) (x : Nat) :=
  C.site x ∧ C.dist θ x≤threshold d e+3*d.H ∧ threshold d e≤C.dist θ x+3*d.H

theorem unblocked :
    C.clear θ e (3*d.H) ↔ ∀ x, ¬C.obstruction θ e x := by
  constructor
  · intro safe x bad
    have := safe x bad.1
    unfold obstruction at bad
    omega
  intro no x site
  by_cases yes : C.dist θ x+3*d.H<threshold d e
  · exact Or.inl yes
  right
  apply Nat.lt_of_not_le
  intro low
  exact no x ⟨site,low,by omega⟩

theorem Valid.obstructed (ok : C.Valid) (h : C.obstruction θ e x) :
    θ+d.lead≤x ∧ x<θ+d.L/10 := by
  obtain ⟨_,upper,lower⟩ := h
  have := threshold_size d e
  have := d.scale
  have := show d.G=1000000*d.R from rfl
  have strong := C.high (θ:=θ) (t:=x) (by omega)
  have := C.metric (p:=θ) (Nat.le_refl θ) (by omega) (show θ≤x by omega)
  exact ⟨strong,ok.close (by omega)⟩

namespace Link
variable (h : Link C F t b l z)
include h

theorem aligned (lo : l≤x) (hi : x≤z) (site : C.site x) : Paired C F t l z x (x+t) :=
  ⟨site,(h.sites _ lo hi).mp site,lo,by omega,Or.inl rfl⟩

theorem signal (same : Paired C F t l z x y) (hi : x<z) : C.signal x=F.signal y := by
  rw [←same.pair.le (by omega)]
  exact h.signals _ same.low hi same.small

theorem crossing (lo : l≤θ+d.lead) (e : Bool) :
    Paired C F t l z (C.cross θ e) (F.cross (θ+t) e) :=
  ⟨(h.small.crossing _ _).1,(h.full.crossing _ _).1,h.floorA lo _,h.floorB lo _,
    h.crossPair lo _⟩

theorem next (a : Paired C F t l z x y) : Paired C F t l z (C.next x) (F.next y) := by
  by_cases early : x<z
  · have tick : C.theta x+t=F.theta y := by
      rw [←a.pair.le (by omega)]
      exact h.clocks _ a.low early a.small
    have bit : C.bit x=F.bit y := by unfold bit; rw [h.signal a early]
    unfold Chart.next
    rw [←tick,←bit]
    exact h.crossing (by have := a.low; have := h.small.tick _ a.small; omega) _
  have past := h.small.progress a.small
  have future := h.full.progress a.full
  have := a.low
  have := a.high
  have := a.pair
  unfold Pair at this
  exact ⟨(h.small.forward a.small).1,(h.full.forward a.full).1,
    by omega,by omega,Or.inr ⟨by omega,by omega⟩⟩

theorem orbit (a : Paired C F t l z x y) (n : Nat) :
    Paired C F t l z (C.orbit x n) (F.orbit y n) := by
  induction n with
  | zero => exact a
  | succ n ih => exact h.next ih

theorem advances (lo : l≤θ+d.lead) (e : Bool) (n : Nat) :
    Paired C F t l z (C.advance θ e n) (F.advance (θ+t) e n) :=
  h.orbit (h.crossing lo _) _

theorem aim (lo : l≤θ+d.lead) (hi : q≤z) :
    C.aim θ r q ↔ F.aim (θ+t) r (q+t) := by
  have a := h.advances lo r.bit (r.depth-1)
  exact h.located a.small a.full a.low a.pair hi

theorem covered (lo : l≤θ+d.lead) (hi : q≤z) :
    C.covered θ e W q ↔ F.covered (θ+t) e W (q+t) := by
  constructor
  · intro old n test
    have a := h.advances lo e n
    have early := (a.pair.under hi).mpr test
    rw [←h.signal a (by omega)]
    exact old _ early
  intro old n test
  have a := h.advances lo e n
  rw [h.signal a (by omega)]
  exact old _ ((a.pair.under hi).mp test)

theorem clearance (lo : l≤θ+d.lead) (room : θ+d.L/10≤z) :
    C.clear θ e (3*d.H) ↔ F.clear (θ+t) e (3*d.H) := by
  rw [unblocked,unblocked]
  constructor
  · intro no a bad
    have := h.full.obstructed bad
    have hi : a-t≤z := by omega
    have eq := h.dist lo hi
    have early := (h.sites (a-t) (by omega) hi).mpr
    rw [show a-t+t=a by omega] at eq early
    exact no (a-t) ⟨early bad.1,by rw [eq]; exact bad.2.1,by rw [eq]; exact bad.2.2⟩
  intro no a bad
  have := h.small.obstructed bad
  have eq := h.dist lo (show a≤z by omega)
  exact no (a+t) ⟨(h.sites _ (by omega) (by omega)).mp bad.1,
    by rw [←eq]; exact bad.2.1,by rw [←eq]; exact bad.2.2⟩
end Link
end
end GSH.Avoider.Chart
