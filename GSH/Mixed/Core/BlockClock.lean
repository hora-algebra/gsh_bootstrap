module

public import GSH.Mixed.Core.VisitBlocks

@[expose] public section

/-!
Location of a proposed hit on a default trajectory, with the
rightmost high column omitted only inside an incomplete block.
-/
set_option autoImplicit false
namespace GSH.Recall.Line
variable {P Q : Line} {f f' x y z i j m n q δ g : Nat}

theorem before_visit (P : Line) (atx : P.chart.step f n=x)
    (live : x < P.bound) (old : y<x) : P.label f y < P.label f x := by
  rw [P.visit atx live]
  exact Nat.lt_succ_of_le (P.label_le.mpr (by omega))

theorem Exposed.earlier (e : P.Exposed Q x) (origins : Seen x f f')
    (room : y ≤ x+1) : P.earlier f y=Q.earlier f' y := by
  have step := e.orbit origins
  apply Nat.le_antisymm
  · have eq := step (Q.earlier f' y)
    have := Q.earlier_def f' y
    apply P.earlier_le.mpr
    unfold Seen at eq
    omega
  · have eq := step (P.earlier f y)
    have := P.earlier_def f y
    apply Q.earlier_le.mpr
    unfold Seen at eq
    omega

theorem Exposed.label (e : P.Exposed Q x) (origins : Seen x f f')
    (room : y ≤ x) : P.label f y=Q.label f' y := by
  have := e.live
  have := e.other
  unfold Line.label
  rw [Nat.min_eq_left (show y+1 ≤ P.bound by omega),
    Nat.min_eq_left (show y+1 ≤ Q.bound by omega)]
  exact e.earlier origins (by omega)

theorem Exposed.arrival (e : P.Exposed Q x) (origins : Seen x f f')
    (room : y ≤ x) : P.arrival f y=Q.arrival f' y := by
  unfold Line.arrival
  rw [e.earlier origins (show y ≤ x+1 by omega)]

/-- The reference is a real visit. The block of the hit is no
more than 400 higher even if shortened. In fact the 1000 lower
cost implies the block is strictly later than the reference. -/
theorem Names.blocks {name : Name} (named : P.Names δ x q name)
    (metric : P.Measured δ g) (basis : P.chart.step f i=x) (start : P.site x) :
    P.label f (P.chart.step x name.count)=P.label f x+name.count ∧
    P.label f x+name.count < P.label f q ∧ P.label f q ≤ P.label f x+name.count+400 := by
  let b := P.chart.step x name.count
  have before : b < q := named.before
  have visit : P.chart.step f (i+name.count)=b := by rw [P.chart.step_add,basis]
  have number : P.label f b=P.label f x+name.count := P.proceed basis rfl named.reference_live
  have one := P.age_gap visit named.alive (Nat.le_of_lt before)
  have count := named.delay_bound metric start one
  have monotone := P.label_mono (f:=f) (Nat.le_of_lt before)
  have later : P.label f b < P.label f q := by
    by_cases yes : P.label f b < P.label f q
    · exact yes
    have exactRef : P.label f b = i+name.count+1 := P.visit visit named.reference_live
    have le : P.label f q ≤ i+name.count+1 := by omega
    have hi := P.label_le.mp le
    have meet : q ≤ P.next b := by
      have qreal := named.alive
      have fore : P.chart.step f (i+name.count+1)=P.next b :=
        (P.chart.step_succ f _).trans (congrArg P.next visit)
      omega
    have cost := metric.approach named.reference_live meet
    have := named.minCost
    have := metric.pos
    unfold b at *
    omega
  exact ⟨number,by omega,by omega⟩

/-- The first visible rank accepted on an unmodified path is a
valid basis. It need not be the very first visit of that path. -/
def Based (P : Line) (f x : Nat) : Prop :=
  P.site x ∧ ∃ i, P.chart.step f i=x

inductive Plan (P : Line) (δ x q n : Nat) : Bool → Prop where
  | orbit : q < P.bound → P.chart.step x n=q → Plan P δ x q n false
  | general (index : Nat) : P.Names δ x q ⟨n,index⟩ → Plan P δ x q n true

namespace Plan
variable {gen : Bool} (w : P.Plan δ x q n gen)
include w

theorem live : q < P.bound := by
  cases w with
  | orbit h => exact h
  | general _ k => exact k.alive

theorem time (metric : P.Measured δ g) (basis : P.Based f x) :
    P.label f x+n ≤ P.label f q ∧ P.label f q ≤ P.label f x+n+400 := by
  obtain ⟨a,i,e⟩ := basis
  cases w with
  | orbit h target =>
    rw [P.proceed e target h]
    omega
  | general _ k =>
    have r := (k.blocks metric e a).2
    exact ⟨Nat.le_of_lt r.1,r.2⟩

theorem atAVisit (basis : P.Based f x) (o : gen=false) :
    ∃ j, P.chart.step f j=q := by
  subst gen
  obtain ⟨_,i,e⟩ := basis
  cases w with
  | orbit _ goal => exact ⟨i+n,by rw [P.chart.step_add,e,goal]⟩

theorem transfer {r : Nat} (e : P.Exposed Q r) (now : P.site r) (past : q ≤ r) :
    Q.Plan δ x q n gen := by
  cases w with
  | orbit _ goal => exact .orbit (Nat.lt_of_le_of_lt past e.other) ((e.orbit_hit past).mp goal)
  | general k name => exact .general k ((e.names now past).mp name)

end Plan
end GSH.Recall.Line
