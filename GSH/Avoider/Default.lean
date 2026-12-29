module

public import GSH.Avoider.Metric

@[expose] public section

/-! Default orbit search and clearance of the two offered thresholds. -/
set_option autoImplicit false
namespace GSH.Avoider
open scoped Classical
noncomputable section
variable {d : Scale} {M V : Type}

def threshold (d : Scale) (bit : Bool) := d.G + if bit then d.g/2 else 0

theorem threshold_size (d : Scale) (bit : Bool) :
    d.G≤threshold d bit ∧ threshold d bit ≤ d.G+d.g/2 := by
  unfold threshold
  split <;> omega

namespace Chart
variable (C : Chart d M V) {θ φ x y p q k : Nat} {e : Bool}

def pass (θ : Nat) (e : Bool) (t : Nat) := C.site t ∧ threshold d e≤C.dist θ t
def cross (θ : Nat) (e : Bool) := first (C.pass θ e)
def bit (x : Nat) := (C.signal x).cmd.packet.bit
def next (x : Nat) := C.cross (C.theta x) (C.bit x)
def clear (θ : Nat) (e : Bool) (k : Nat) :=
  ∀ t, C.site t → C.dist θ t+k<threshold d e ∨ threshold d e+k<C.dist θ t

theorem above {x : Nat} (ok : C.pass θ e x) :
    θ+d.G≤x := by
  have := (threshold_size d e).1
  have := ok.2
  have := C.short θ x
  have := d.scale
  omega

theorem high {t : Nat} (test : d.G/2≤C.dist θ t) :
    θ+d.lead≤t := by
  have := C.short θ t
  have := d.width
  have := d.positive
  unfold Scale.G Scale.R at test
  unfold Scale.lead Scale.R
  omega

theorem steady (safe : C.clear θ e k)
    (lo : θ≤φ+k) (hi : φ≤θ+k) :
    C.cross θ e=C.cross φ e := by
  have all : C.pass θ e=C.pass φ e := by
    funext t
    apply propext
    have := C.controlled (j:=t) lo hi
    constructor
    · rintro ⟨site,ok⟩
      exact ⟨site,by have := safe _ site; omega⟩
    · rintro ⟨site,ok⟩
      exact ⟨site,by have := safe _ site; omega⟩
  rw [cross,all,cross]

theorem stable (safe : C.clear θ e (k+x))
    (lo : θ≤φ+x) (hi : φ≤θ+x) : C.clear φ e k := by
  intro t site
  have := safe t site
  have := C.controlled (j:=t) lo hi
  omega

namespace Valid
variable {C} (ok : C.Valid)
include ok

theorem reached (θ : Nat) (e : Bool) : ∃ t, C.pass θ e t := by
  obtain ⟨t,site,lo,_⟩ := ok.dense (θ+d.lead+d.L/10)
  have := C.monotone lo
  have := ok.many (θ+d.lead)
  have := C.far (show θ+d.lead≤t by omega)
  have := d.scale
  have := threshold_size d e
  exact ⟨t,site,by omega⟩

theorem crossing (θ : Nat) (e : Bool) : C.pass θ e (C.cross θ e) :=
  (first_ok (ok.reached θ e)).1

/-- Go first to the initial crossing in letter coordinates. Since
distance changes by at most one, there is no overshoot yet. Only
the wait from this coordinate to the first site remains to pay. -/
theorem at_level (θ : Nat) (e : Bool) :
    ∃ z, θ+d.lead≤z ∧ z≤C.cross θ e ∧ C.dist θ z=threshold d e ∧
      ∀ j, z≤j → j<C.cross θ e → ¬C.site j := by
  obtain ⟨t,_,yes⟩ := ok.reached θ e
  let test := fun k => threshold d e≤C.dist θ k
  let z := first test
  have attained : test z := (first_ok (P:=test) ⟨_,yes⟩).1
  change threshold d e≤C.dist θ z at attained
  have zt : z≤C.cross θ e := first_le (P:=test) (ok.crossing θ e).2
  have := (threshold_size d e).1
  have := d.scale
  have := C.short θ z
  have old : C.dist θ (z-1)<threshold d e := by
    apply Nat.lt_of_not_le
    intro bad
    have : z≤z-1 := first_le (P:=test) bad
    omega
  have := C.grow (θ:=θ) (show z-1≤z by omega)
  refine ⟨z,C.high (by omega),zt,by omega,?_⟩
  intro j late before site
  have up := (C.grow (θ:=θ) late).1
  have arrived : C.cross θ e≤j :=
    first_le (P:=C.pass θ e) ⟨site,by omega⟩
  omega

theorem overshoot (θ : Nat) (e : Bool) :
    C.dist θ (C.cross θ e)≤threshold d e+3*d.R := by
  obtain ⟨z,high,early,reach,wait⟩ := ok.at_level θ e
  have := C.waiting early wait
  have := C.far high
  have := C.far (Nat.le_trans high early)
  omega

theorem motion (θ : Nat) (e : Bool) (lo : p≤θ) (hi : θ≤p+2*d.H) :
    C.site (C.cross θ e) ∧ p+d.G≤C.cross θ e ∧
    C.cost p+(d.G-2*d.R) ≤ C.cost (C.cross θ e) ∧
    C.cost (C.cross θ e) ≤ C.cost p+(d.G+7*d.R) := by
  have pass := ok.crossing θ e
  have := C.above pass
  have := pass.2
  have := C.metric lo hi (show p≤C.cross θ e by omega)
  have := threshold_size d e
  have := d.source
  have := C.monotone (show p≤C.cross θ e by omega)
  have := ok.overshoot θ e
  exact ⟨pass.1,by omega,by omega,by omega⟩

theorem forward (site : C.site p) :
    C.site (C.next p) ∧ p+d.G≤C.next p ∧
    C.cost p+(d.G-2*d.R) ≤ C.cost (C.next p) ∧
    C.cost (C.next p) ≤ C.cost p+(d.G+7*d.R) :=
  ok.motion _ _ (ok.tick p site).1 (ok.tick p site).2

theorem progress (site : C.site p) : p<C.next p := by
  have := ok.forward site
  have := d.scale
  omega

theorem distinct (left : C.site x) (right : C.site y) (order : x<y)
    (later : d.G/2≤C.dist θ x) : C.dist θ x+d.g≤C.dist θ y := by
  have high := C.high later
  have := C.far high
  have := C.far (show θ+d.lead≤y by omega)
  have := ok.gap left right order
  omega

theorem unique (a : C.site x) (b : C.site y)
    (before : C.dist θ x≤d.G+5*d.H) (above : d.G≤C.dist θ x+5*d.H)
    (atY : C.dist θ y≤d.G+d.g/2+5*d.H)
    (fromY : d.G+d.g/2≤C.dist θ y+5*d.H) : False := by
  have := d.width
  have := d.positive
  have enough : 100*d.H<d.G := by unfold Scale.G Scale.R; omega
  have order : x<y := by
    apply Nat.lt_of_not_le
    intro rev
    have := C.grow (θ:=θ) rev
    omega
  have := ok.distinct (θ:=θ) a b order (by omega)
  omega

theorem clearance (θ : Nat) : ∃ e, C.clear θ e (5*d.H) := by
  by_cases easy : C.clear θ false (5*d.H)
  · exact ⟨_,easy⟩
  have first : ∃ x, C.site x ∧ C.dist θ x≤d.G+5*d.H ∧ d.G≤C.dist θ x+5*d.H := by
    by_cases old : ∃ x, C.site x ∧ C.dist θ x≤d.G+5*d.H ∧ d.G≤C.dist θ x+5*d.H
    · exact old
    apply False.elim
    apply easy
    intro x site
    have none : ¬(C.dist θ x≤d.G+5*d.H ∧ d.G≤C.dist θ x+5*d.H) :=
      fun h => old ⟨x,site,h⟩
    simp only [threshold,Bool.false_eq_true,ite_false]
    omega
  obtain ⟨x,a,l,r⟩ := first
  refine ⟨true,?_⟩
  intro y b
  have deny : ¬(C.dist θ y≤d.G+d.g/2+5*d.H ∧ d.G+d.g/2≤C.dist θ y+5*d.H) :=
    fun h => ok.unique a b l r h.1 h.2
  simp only [threshold,ite_true]
  omega

theorem offer (site : C.site p) : ∃ e, ∀ c, p≤c → c≤p+d.H → C.clear c e (3*d.H) := by
  obtain ⟨e,h⟩ := ok.clearance (C.theta p)
  refine ⟨e,?_⟩
  intro c lo hi
  have := ok.tick p site
  exact C.stable (x:=2*d.H) (by rwa [show 3*d.H+2*d.H=5*d.H by omega]) (by omega) (by omega)
end Valid
end Chart
end
end GSH.Avoider
