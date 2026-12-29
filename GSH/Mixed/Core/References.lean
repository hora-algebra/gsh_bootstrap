module

public import GSH.Mixed.Core.StopGap
public import GSH.Mixed.Core.AngularTime

@[expose] public section

/-!
The visible-list tests of §13.4. The first actual visit on a
single U need not be its next visit. All first sites in this file
are obtained by finite searches. A failed search never licenses an
actual ordinary payment.
-/
set_option autoImplicit false
namespace GSH.Recall.Line
variable {P Q : Line} {δ g p f t a b c u x y z n R L H : Nat}

def Clear (P : Line) (x R : Nat) :=
  ∀ i, i < P.bound → P.site i → i+R < x ∨ x+R < i

theorem gap_pick (P : Line) (order : x ≤ y)
    (empty : ∀ i, i < P.bound → P.site i → x ≤ i → i < y → False) :
    P.pick x=P.pick y := by
  have left : P.pick x ≤ P.pick y := search_mono _ _ order
  have e : IsFirst P.site P.bound x (P.pick x) := search _ _ _
  by_cases inWord : P.pick x < P.bound
  · have ok := e.yes inWord
    have := e.lower
    have later : y ≤ P.pick x := Nat.le_of_not_lt (empty _ inWord ok (by omega))
    exact Nat.le_antisymm left ((search _ _ _).least _ later inWord ok)
  · have := (search P.site P.bound y).upper
    unfold pick at *
    omega

theorem Clear.move (empty : P.Clear t R) (l : t ≤ x+R) (r : x ≤ t+R) :
    P.pick t = P.pick x := by
  by_cases o : t ≤ x
  · apply P.gap_pick o
    intro i hi ok _ _
    have := empty i hi ok
    omega
  · symm
    apply P.gap_pick (by omega)
    intro i hi ok _ _
    have := empty i hi ok
    omega

/-- Select the bit before deciding a trial in the family.
Every center in the allowed span has the requested margin. -/
theorem common_bit (metric : P.Measured δ g) (small : 4*(H+R+1) < g) (a : Nat) :
    ∃ bit, (bit=0 ∨ bit=g/2) ∧
      ∀ x, a ≤ x → x ≤ a+H →
        P.Clear (x+bit) R ∧ P.pick (x+bit)=P.pick (a+bit) := by
  have option : ∃ bit, (bit=0 ∨ bit=g/2) ∧ P.Clear (a+bit) (R+H) := by
    by_cases first : P.Clear (a+0) (R+H)
    · exact ⟨0,Or.inl rfl,first⟩
    obtain ⟨i,live,ok,left,right⟩ :
        ∃ i, i<P.bound ∧ P.site i ∧ a ≤ i+(R+H) ∧ i ≤ a+(R+H) := by
      apply Classical.byContradiction
      intro no
      apply first
      intro i hi yes
      by_cases near : a≤i+(R+H) ∧ i≤a+(R+H)
      · exact False.elim (no ⟨i,hi,yes,near⟩)
      omega
    refine ⟨g/2,Or.inr rfl,?_⟩
    intro j atj there
    by_cases old : j+(R+H)<a+g/2
    · exact Or.inl old
    have := metric.spaced i j (by omega) atj ok there
    omega
  obtain ⟨bit,e,clear⟩ := option
  refine ⟨bit,e,?_⟩
  intro x lo hi
  refine ⟨?_,(clear.move (by omega) (by omega)).symm⟩
  intro j live yes
  have := clear j live yes
  omega

theorem next_visible (metric : P.Measured δ g)
    (early : p ≤ t) (visit : t ≤ P.next p) (live : P.next p < P.bound) :
    P.Visible δ (P.pick t) (P.next p) ∧ p ≤ P.pick t ∧
    P.clock δ (P.pick t) ≤ P.clock δ p+100*δ := by
  have succ := P.next_site live
  have after : P.pick t ≤ P.next p := (search _ _ _).least _ visit live succ
  have past : min t P.bound ≤ P.pick t := (search _ _ _).lower
  have before := P.ordered δ (show p ≤ P.pick t by omega)
  have soon := P.ordered δ after
  have upper := metric.cost_high (Nat.lt_trans (P.next_adv _) live)
  exact ⟨⟨live,succ,after,by omega⟩,by omega,by omega⟩

def startAt (P : Line) (f x : Nat) := P.chart.step f (P.earlier f x)

theorem startAt_valid (legal : f<P.bound → P.site f)
    (live : P.startAt f a<P.bound) : P.Based f (P.startAt f a) := by
  refine ⟨?_,P.earlier f a,rfl⟩
  by_cases none : P.earlier f a=0
  · unfold startAt at *
    rw [none,Chart.step_zero] at live ⊢
    exact legal live
  exact P.iterate_sites (by omega) live

theorem startAt_time (metric : P.Measured δ g)
    (begins : P.clock δ f ≤ P.clock δ a+100*δ)
    (live : P.startAt f a<P.bound) :
    P.clock δ (P.startAt f a) ≤ P.clock δ a+100*δ := by
  unfold startAt at *
  cases count : P.earlier f a with
  | zero => exact begins
  | succ i =>
    have previous := P.lt_earlier.mp (show i<P.earlier f a by omega)
    have later : a ≤ P.chart.step f (P.earlier f a) := P.earlier_def _ _
    have prior := metric.cost_high (show P.chart.step f i < P.bound by omega)
    have := P.ordered δ (Nat.le_of_lt previous)
    exact Nat.le_trans prior (by omega)

/-- x is the low opening slot, t is the threshold (not the first
site). It can be far before x, provided the first site is later.
The pre-counting travel fits in 50 blocks. -/
theorem low_start (metric : P.Measured δ g)
    (legal : f<P.bound → P.site f)
    (begins : P.clock δ f ≤ P.clock δ x+100*δ)
    (passed : x < P.pick t) (short : t ≤ x+105*δ)
    (live : P.startAt f (P.pick t)<P.bound) :
    let w := P.startAt f (P.pick t)
    P.Visible δ (P.pick t) w ∧ P.Based f w ∧ x < w ∧
    P.clock δ w ≤ P.clock δ x+245*δ ∧
    P.label f w ≤ P.label f x+50 := by
  let w := P.startAt f (P.pick t)
  have lower := P.ordered δ (Nat.le_of_lt passed)
  have start := P.ending (δ:=δ) x t short
  have next := P.wait_cost δ t
  have basis : P.Based f w := startAt_valid legal live
  have high : P.clock δ w ≤ P.clock δ (P.pick t)+100*δ :=
    startAt_time metric (by omega) live
  have pos : P.pick t ≤ w := P.earlier_def _ _
  have alive : w<P.bound := live
  have upper := P.across (x:=x) (y:=w) (n:=49) metric legal (by
    rw [Nat.min_eq_left (Nat.le_of_lt alive)]
    omega)
  exact ⟨⟨live,basis.1,pos,by change P.clock δ w ≤ _; omega⟩,basis,by change x < w; omega,
    by change P.clock δ w ≤ _; omega,upper⟩

end GSH.Recall.Line
