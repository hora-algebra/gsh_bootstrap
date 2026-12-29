module

public import GSH.Mixed.Core.Recall

@[expose] public section

/-!
Finite charts for Sections 13.1–5 and 26.1. The exclusion of a stop
itself is explicit. When the last word gap can be used, the bound
is one more than that gap. When a hard closes the segment, the bound
is the hard stop and sites used before it are strictly earlier.

Outside the segment a purely formal successor i ↦ i+1 separates
successive misses. Real comparisons always use an argument strictly
below the bound or compare a missed value to the bound.
-/
set_option autoImplicit false

namespace GSH.Recall

def first (F : Nat → Bool) (bound x : Nat) : Nat :=
  if x < bound then
    if F x then x else first F bound (x+1)
  else bound
termination_by bound - x

structure IsFirst (F : Nat → Bool) (b x y : Nat) : Prop where
  upper : y ≤ b
  lower : min x b ≤ y
  yes : y < b → F y
  least : ∀ i, x ≤ i → i < b → F i → y ≤ i

theorem search (F : Nat → Bool) (b x : Nat) : IsFirst F b x (first F b x) := by
  rw [first]
  by_cases h : x < b
  · rw [ite_eq_left h]
    by_cases f : F x
    · rw [ite_eq_left f]
      exact ⟨Nat.le_of_lt h, Nat.min_le_left _ _, fun _ => f, fun _ e _ _ => e⟩
    · rw [ite_eq_right f]
      have r := search F b (x+1)
      refine ⟨r.upper, ?_, r.yes, ?_⟩
      · have := r.lower
        omega
      · intro i hi hi' fi
        by_cases e : x = i
        · subst i; exact False.elim (f fi)
        exact r.least i (by omega) hi' fi
  · rw [ite_eq_right h]
    exact ⟨Nat.le_refl _,Nat.min_le_right _ _,by omega,by intro; omega⟩
termination_by b - x

theorem search_mono (F : Nat → Bool) (b : Nat) {x z : Nat} (h : x ≤ z) :
    first F b x ≤ first F b z := by
  have a := search F b x
  have c := search F b z
  by_cases e : first F b z < b
  · have := c.lower
    exact a.least _ (by omega) e (c.yes e)
  · have := a.upper
    omega

theorem search_change {F G : Nat → Bool} {b x : Nat}
    (same : ∀ i, x ≤ i → i < b → F i = G i) : first F b x = first G b x := by
  have a := search F b x
  have c := search G b x
  have a1 := a.lower
  have c1 := c.lower
  have a2 := a.upper
  have c2 := c.upper
  apply Nat.le_antisymm
  · by_cases e : first G b x < b
    · have e' : x ≤ first G b x := by omega
      exact a.least _ e' e ((same _ e' e).trans (c.yes e))
    · omega
  · by_cases e : first F b x < b
    · have e' : x ≤ first F b x := by omega
      exact c.least _ e' e ((same _ e' e).symm.trans (a.yes e))
    · omega

/-- theta is the full first threshold, including Δ+300R.
The field delay is the second displacement, normally 5Δ. -/
structure Line where
  bound : Nat
  site : Nat → Bool
  post : Nat → Bool
  marked : ∀ i, i < bound → post i → site i
  theta : Nat → Nat
  mono : ∀ {i j}, i ≤ j → theta i ≤ theta j
  ahead : ∀ i, i < theta i
  delay : Nat

namespace Line
variable (A : Line)

def pick := first A.site A.bound
def force (p : Nat) := first A.post A.bound (p+1)
def probe (p : Nat) := A.pick (A.theta p)
def ordinary (p : Nat) := A.pick (A.probe p + A.delay)

def next (p : Nat) :=
  if p < A.bound then min (A.ordinary p) (A.force p) else p+1

theorem next_bounded {p : Nat} (live : p < A.bound) :
    A.next p ≤ A.bound := by
  have up := (search A.site A.bound (A.probe p + A.delay)).upper
  rw [next,ite_eq_left live]
  exact Nat.le_trans (Nat.min_le_left _ _) up

theorem next_adv (p : Nat) : p < A.next p := by
  by_cases h : p < A.bound
  · have a := A.ahead p
    have b : min (A.theta p) A.bound ≤ A.probe p := (search _ _ _).lower
    have c : min (A.probe p + A.delay) A.bound ≤ A.ordinary p := (search _ _ _).lower
    have d : min (p+1) A.bound ≤ A.force p := (search _ _ _).lower
    rw [next,ite_eq_left h]
    omega
  · rw [next,ite_eq_right h]; omega

theorem next_mono {p q : Nat} (h : p ≤ q) : A.next p ≤ A.next q := by
  by_cases lq : q < A.bound
  · have lp := Nat.lt_of_le_of_lt h lq
    rw [next,next,ite_eq_left lp,ite_eq_left lq]
    have f : A.force p ≤ A.force q := search_mono _ _ (Nat.succ_le_succ h)
    have a : A.probe p ≤ A.probe q := search_mono _ _ (A.mono h)
    have b : A.ordinary p ≤ A.ordinary q :=
      search_mono _ _ (Nat.add_le_add_right a A.delay)
    omega
  · conv => rhs; rw [next,ite_eq_right lq] -- expand only the right-hand occurrence
    by_cases lp : p < A.bound
    · have := A.next_bounded lp
      omega
    · rw [next,ite_eq_right lp]; omega

def chart : Chart := ⟨A.next,A.next_mono,A.next_adv⟩

theorem next_site {p : Nat} (h : A.next p < A.bound) : A.site (A.next p) := by
  have l := Nat.lt_trans (A.next_adv p) h
  by_cases ho : A.ordinary p ≤ A.force p
  · have eq : A.next p = A.ordinary p := by rw [next,ite_eq_left l,Nat.min_eq_left ho]
    rw [eq] at h ⊢
    exact (search _ _ _).yes h
  · have eq : A.next p = A.force p := by rw [next,ite_eq_left l,Nat.min_eq_right (by omega)]
    rw [eq] at h ⊢
    exact A.marked _ h ((search _ _ _).yes h)

theorem must {c : Nat} (h : c < A.bound) (pc : A.post c) : A.chart.compulsory c := by
  intro i hi
  have hf : A.force i ≤ c := (search _ _ _).least c hi h pc
  change A.next i ≤ c
  rw [next,ite_eq_left (Nat.lt_trans hi h)]
  exact Nat.le_trans (Nat.min_le_right _ _) hf

theorem through {p c n : Nat} (h : c < A.bound) (pc : A.post c)
    (early : p ≤ c) (late : c ≤ A.chart.step p n) :
    ∃ k, k ≤ n ∧ A.chart.step p k = c := by
  obtain ⟨m,e⟩ := A.chart.reaches (A.must h pc) early
  exact ⟨m,A.chart.time_iff.mp (Nat.le_trans (Nat.le_of_eq e) late),e⟩

theorem absorb {p m n : Nat} (h : m ≤ n) (late : A.bound ≤ A.chart.step p m) :
    A.bound ≤ A.chart.step p n := Nat.le_trans late (A.chart.order_time h p)

/-- All positive finite steps of a prospective argument are sites,
even when the argument itself was not a site. -/
theorem iterate_sites {p n : Nat} (positive : 0 < n)
    (h : A.chart.step p n < A.bound) : A.site (A.chart.step p n) := by
  cases n with
  | zero => omega
  | succ n => exact A.next_site h


/-- The two lines may have different sites through the collar before
the threshold of s. After s their compulsory posts must coincide. -/
structure Common (B : Line) (s : Nat) : Prop where
  stop : A.bound = B.bound
  tail : ∀ i, A.theta s ≤ i → i < A.bound → A.site i = B.site i
  post : ∀ i, s < i → i < A.bound → A.post i = B.post i
  threshold : ∀ i, s ≤ i → A.theta i = B.theta i
  wait : A.delay = B.delay

namespace Common
variable {A B : Line} {s : Nat} (h : A.Common B s)
include h

theorem symmetric : B.Common A s where
  stop := h.stop.symm
  tail i hi ib := (h.tail i (by rwa [h.threshold s (Nat.le_refl _)])
    (by rwa [h.stop])).symm
  post i hi ib := (h.post i hi (by rwa [h.stop])).symm
  threshold i hi := (h.threshold _ hi).symm
  wait := h.wait.symm

theorem pick {i : Nat} (hi : A.theta s ≤ i) : A.pick i = B.pick i := by
  unfold Line.pick
  rw [←h.stop]
  exact search_change (fun j le => h.tail j (Nat.le_trans hi le))

theorem compulsory {i : Nat} (hi : s ≤ i) : A.force i = B.force i := by
  unfold force
  rw [←h.stop]
  exact search_change (fun j le => h.post j (Nat.lt_of_le_of_lt hi le))

theorem probe {i : Nat} (hi : s ≤ i) : A.probe i = B.probe i := by
  unfold Line.probe
  rw [←h.threshold i hi,h.pick (A.mono hi)]

theorem ordinary {i : Nat} (hi : s ≤ i) : A.ordinary i = B.ordinary i := by
  unfold Line.ordinary
  rw [←h.probe hi,←h.wait]
  have low : min (A.theta i) A.bound ≤ A.probe i := (search _ _ _).lower
  by_cases long : A.theta s ≤ A.probe i + A.delay
  · exact h.pick long
  · have z := A.mono hi
    have bd : A.bound ≤ A.probe i + A.delay := by omega
    have x := search A.site A.bound (A.probe i + A.delay)
    have y := search B.site A.bound (A.probe i + A.delay)
    have xa := x.lower; have xb := x.upper
    have ya := y.lower; have yb := y.upper
    unfold Line.pick
    rw [←h.stop]
    omega

theorem successor {i : Nat} (hi : s ≤ i) : A.next i = B.next i := by
  unfold next
  rw [h.stop,h.ordinary hi,h.compulsory hi]

theorem orbit {i : Nat} (hi : s ≤ i) (n : Nat) :
    A.chart.step i n = B.chart.step i n :=
  A.chart.common_suffix B.chart (fun _ hj => h.successor hj) hi n

theorem old_bound {p : Nat} (old : p ≤ s) (d : Nat) :
    A.chart.step p d ≤ B.chart.step s d := by
  rw [←h.orbit (Nat.le_refl s)]
  exact A.chart.order_start old d

theorem earlier_terminal {p d : Nat} (old : p ≤ s)
    (term : A.bound ≤ A.chart.step p d) : B.bound ≤ B.chart.step s d := by
  rw [←h.stop]
  exact Nat.le_trans term (h.old_bound old d)

theorem no_old_hit {p d k : Nat} (old : p ≤ s) (within : k ≤ d)
    (cap : B.chart.step s d < B.bound) : A.chart.step p k < A.bound := by
  rw [h.stop]
  exact Nat.lt_of_le_of_lt (Nat.le_trans (A.chart.order_time within p)
    (h.old_bound old d)) cap

theorem late_post {p k d : Nat} (young : k ≤ d)
    (late : B.chart.step s d < A.chart.step p k) : s < p := by
  rw [←h.orbit (Nat.le_refl s)] at late
  exact A.chart.fresh_witness young late

theorem mandatory {c : Nat} (late : s < c) (live : c < A.bound) (p : A.post c) :
    B.chart.compulsory c := by
  apply B.must (by rwa [←h.stop])
  rw [←h.post c late live]
  exact p

end Common

/-- A prefix interrogation uses only completed steps: the d-th
successor has not landed strictly before q. For d = 0 the distinction
is uninteresting; the manuscript always has d positive. -/
def Fewer (p d q : Nat) : Prop :=
  ¬ ∃ k, d ≤ k ∧ A.chart.step p k < q ∧ A.chart.step p k < A.bound

theorem fewer_iff {p d q : Nat} (h : q ≤ A.bound) :
    A.Fewer p d q ↔ q ≤ A.chart.step p d := by
  constructor
  · intro strict
    apply Nat.le_of_not_gt
    intro bad
    exact strict ⟨d,Nat.le_refl _,bad,Nat.lt_of_lt_of_le bad h⟩
  · rintro done ⟨k,dk,lt,_⟩
    exact Nat.not_le_of_lt lt (Nat.le_trans done (A.chart.order_time dk p))

/-- A possible post already beyond the stop makes the terminal
condition true without any ordinary step being counted. -/
theorem missing_post {p d : Nat} (past : A.bound ≤ p) :
    A.Fewer p d A.bound := by
  rw [A.fewer_iff (Nat.le_refl _)]
  exact Nat.le_trans past (A.chart.order_time (m:=0) (Nat.zero_le d) p)

theorem no_old_terminal {B : Line} {s p d : Nat} (common : A.Common B s)
    (old : p ≤ s) (cap : B.chart.step s d < B.bound) :
    ¬ A.Fewer p d A.bound := by
  rw [A.fewer_iff (Nat.le_refl _)]
  exact Nat.not_le_of_lt (common.no_old_hit old (Nat.le_refl _) cap)

/-- Iterating to a landing in an open segment forces exactly one
count. A missed or truncated value cannot force a fictitious count. -/
theorem ordinal {p q d k : Nat} (live : q < A.bound)
    (hit : A.chart.step p k = q) : A.Fewer p d q ↔ k ≤ d := by
  rw [A.fewer_iff (Nat.le_of_lt live),←hit,A.chart.time_iff]

end Line
end GSH.Recall
