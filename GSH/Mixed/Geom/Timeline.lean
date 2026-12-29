module

public import GSH.Mixed.Geom.Location
public import GSH.Mixed.Core.Window
public import GSH.Mixed.Core.VisibleList

@[expose] public section

/-!
The actual structural site chart. Absolute times and integer
distances are natural numbers in the GSH.Recall representation.
The site at a last usable gap is included by taking the exclusive
bound one greater. A hard can terminate the chart earlier.
-/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {t : Tape α M D g.d} {x b c z p q i : Nat}

abbrev Code (α M : Type) := GSH.Sites.Coding (Decorated α M)

theorem code_exists (ha : Listed α) (hm : Listed M) : Nonempty (Code α M) := by
  have ho : Listed (Option M) := by
    obtain ⟨l,e⟩ := hm
    refine ⟨none :: l.map some,?_⟩
    intro x
    cases x <;> simp [e]
  obtain ⟨l,all⟩ := ha.prod ho
  obtain ⟨r,cap,inj⟩ := GSH.Mix.Keys.numbering l
  exact ⟨l.length+1,Nat.zero_lt_succ _,r,
    fun x => Nat.lt_succ_of_lt (cap x (all _)),fun {x y} => inj x y (all _) (all _)⟩

structure Ruler (s : GSH.Sites.Scale) where
  scalar : Nat → Nat
  monotone : ∀ i j, i ≤ j → scalar i ≤ scalar j
  close : ∀ i, i ≤ scalar i+s.R ∧ scalar i ≤ i+s.R

def Tape.timeline (T : Action α M V) (R : Raw α g) (s : GSH.Sites.Scale)
    (C : Code α M) (t : Tape α M D g.d) (stop : Nat) (ruler : Ruler s) :
    GSH.Sites.Raw s where
  stop := stop
  signal := GSH.Sites.Minima.active s C (observed T R t) ((letters t).length+1)
  center := center T R s t
  compulsory := compulsory T R s t
  designated := fun _ h => h.center
  scalar := ruler.scalar
  monotone := ruler.monotone
  close := ruler.close

/-- A chart on a complete admissible tape. The ruler will
be obtained by tiling, with the same markers as the chart. -/
structure Timeline (T : Action α M V) (R : Raw α g) (s : GSH.Sites.Scale)
    (C : Code α M) (L : Nat) (D : Type) where
  text : Tape α M D g.d
  ruler : Ruler s
  stop : Nat
  within : stop ≤ (Tape.letters text).length+1
  syntax_ok : Tape.WellFormed L text
  space : Wide s g.d L

variable {C : Code α M}
namespace Timeline
variable (A : Timeline T R s C L D)

def observed := Tape.observed T R A.text

def chart : GSH.Sites.Raw s := Tape.timeline T R s C A.text A.stop A.ruler

def line : GSH.Recall.Line := A.chart.line

def signals : GSH.Sites.Signals s A.observed A.chart :=
  GSH.Sites.Minima.actual C A.space.room A.within (fun _ => Iff.rfl)

def ends : GSH.Sites.Ends s A.observed A.chart where
  room := A.space.room
  br := Tape.br T R s A.text
  actual := fun _ h => (Tape.center.br h).1.2.gap
  close := fun _ h => Tape.center.close h A.space.align
  unique := fun _ _ h h' => Tape.center.unique h h'
  long := fun _ h => Tape.compulsory.long h A.syntax_ok A.space

theorem valid : A.chart.Valid := A.ends.valid A.signals

theorem metric : A.line.Measured s.δ s.g := A.chart.measured A.valid

theorem bounded : A.line.bound = A.stop := rfl

theorem site (x : Nat) : A.line.site x ↔ A.chart.site x := A.chart.detected x

theorem post (x : Nat) : A.line.post x ↔ A.chart.post x := A.chart.required x

theorem threshold (x : Nat) :
    x + s.δ + 299*s.R ≤ A.line.theta x ∧ A.line.theta x ≤ x+2*s.δ := A.chart.threshold x

theorem signal_at (z : Nat) : A.chart.signal z ↔
    z+61*s.g ≤ (Tape.letters A.text).length ∧ GSH.Sites.Minima.future s C A.observed z := by
  change _+_ < _+1 ∧ _ ↔ _
  exact and_congr (by omega) Iff.rfl

theorem witness (old : A.line.site x) (live : x < A.stop) :
    ∃ z, A.chart.signal z ∧ z+s.δ ≤ x+4*s.R ∧ x ≤ z+s.δ+4*s.R :=
  A.ends.witness A.signals ((A.site _).mp old) live

theorem key (old : A.line.site x) (live : x < A.stop) :
    ∃ z, GSH.Sites.Key s A.observed z ∧
      z+s.δ ≤ x+5*s.R ∧ x ≤ z+s.δ+5*s.R ∧ z+20*s.g ≤ (Tape.letters A.text).length := by
  obtain ⟨z,h,l,r⟩ := A.witness old live
  have := A.space.room
  have := ((A.signal_at _).mp h).1
  exact ⟨_,A.signals.select z h,by omega,by omega,by omega⟩

theorem vacant {m n : Nat} (low : GSH.Sites.Low s A.observed m n)
    (l : m+s.δ+10*s.R ≤ x) (r : x+10*s.R ≤ n+s.δ)
    (live : x < A.stop) : ¬ A.line.site x :=
  fun h => A.ends.vacant A.signals low l r live ((A.site _).mp h)

theorem ahead (p : Nat) : p < A.line.next p := A.line.next_adv p

theorem ordered (h : p ≤ q) : A.line.next p ≤ A.line.next q := A.line.next_mono h

def cost (p : Nat) : Nat := A.line.clock s.δ p

theorem cost_mono (h : p ≤ q) : A.cost p ≤ A.cost q := A.line.ordered s.δ h

theorem cost_step (here : A.line.site p) (live : A.line.next p < A.stop) :
    A.cost p + 5*s.δ ≤ A.cost (A.line.next p) ∧ A.cost (A.line.next p) ≤ A.cost p+100*s.δ :=
  ⟨A.metric.cost_low here live,A.metric.cost_high (Nat.lt_trans (A.ahead _) live)⟩

theorem cost_short (live : p < A.stop) (endAt : q ≤ A.line.next p) :
    A.cost q ≤ A.cost p + 100*s.δ := A.metric.approach live endAt

end Timeline
end
end GSH.Mixed.Geom
