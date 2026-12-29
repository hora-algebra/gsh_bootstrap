module

public import GSH.Mixed.Engine

@[expose] public section

/-!
Opening and discharge on the ordinary board. Eligibility,
real availability of a queried child, and occurrence before
an earlier payment are distinct conditions. These lemmas do
not assume that the signed-table winner was necessarily usable.
-/
set_option autoImplicit false
namespace GSH.Pay.Board
open GSH.Control GSH.Forecast
open scoped Classical
noncomputable section

variable {I K S X : Type} (D : Board I K S) (L : Limits) (A : Tape K)

def Quiet (t : Nat) : Prop := ∀ n, n ≤ t → first L A (D.focus n).queue=none

/-- A key usable on the unaltered trajectory. There is no
first-winner claim here. -/
structure Ready (i : I) (a : Answer K S) : Prop where
  member : i ∈ D.keys
  valid : D.valid i
  tests : D.E.Wins i
  actual : (D.action i).run L A=some a

variable {D L A} {i j : I} {a b : Answer K S} {t n : Nat}

theorem ready (won : first L A D.queue=some (i,a)) : D.Ready L A i a := by
  obtain ⟨test,valid,actual⟩ := D.won won
  exact ⟨D.member won,valid,test,actual⟩

theorem Ready.here (r : D.Ready L A i a) :
    first L A (D.focus (D.E.hits i)).queue=some (i,a) :=
  D.local_iff.mpr ⟨⟨r.member,r.valid,rfl⟩,r.tests,r.actual⟩

theorem Quiet.before (q : D.Quiet L A t) (r : D.Ready L A i a) :
    t < D.E.hits i := by
  by_cases early : D.E.hits i ≤ t
  · have clash := q _ early
    rw [r.here] at clash
    contradiction
  · omega

theorem quiet_of_first (win : first L A D.queue=some (i,a)) (earlier : t < D.E.hits i) :
    D.Quiet L A t := fun _ le => D.no_earlier win (Nat.lt_of_le_of_lt le earlier)

theorem Quiet.extend (prior : D.Quiet L A t)
    (gap : ∀ i, i ∈ D.keys → D.valid i → t < D.E.hits i → D.E.hits i ≤ n → False) :
    D.Quiet L A n := by
  intro s le
  by_cases passed : s ≤ t
  · exact prior _ passed
  cases h : first L A (D.focus s).queue with
  | none => rfl
  | some p =>
    obtain ⟨j,x⟩ := p
    obtain ⟨⟨m,v,e⟩,_,_⟩ := D.local_iff.mp h
    exact False.elim (gap _ m v (by omega) (by omega))

theorem Ready.first_of (r : D.Ready L A i a)
    (earliest : ∀ j b, D.Ready L A j b → D.E.hits j < D.E.hits i → False) :
    first L A D.queue=some (i,a) := by
  cases paid : first L A D.queue with
  | none =>
    have clash := D.absent paid (D.E.hits i)
    rw [r.here] at clash
    contradiction
  | some pair =>
    obtain ⟨j,b⟩ := pair
    have other := ready paid
    by_cases later : D.E.hits i < D.E.hits j
    · have clash := D.no_earlier paid later
      rw [r.here] at clash
      contradiction
    have same := D.E.unique other.tests r.tests (by
      have : ¬D.E.hits j < D.E.hits i := earliest j b other
      omega)
    subst j
    exact other.here.symm.trans r.here

theorem Ready.force (r : D.Ready L A i a) (prior : D.Quiet L A (D.E.beginAt i))
    (protectedVisit : D.E.role i=.visit → ∀ j b, D.Ready L A j b →
      D.E.beginAt j<D.E.beginAt i → D.E.general j → D.E.hit j=D.E.start i → False) :
    first L A D.queue=some (i,a) := by
  apply r.first_of
  intro j b owner earlier
  by_cases lt : D.E.beginAt j<D.E.beginAt i
  · obtain ⟨p,g,h,_⟩ := D.E.overlap owner.tests r.tests lt (prior.before owner)
    exact protectedVisit p j b owner lt g h
  by_cases rev : D.E.beginAt i<D.E.beginAt j
  · have := D.E.earlier_hit r.tests owner.tests rev
    omega
  have eq := D.E.distinct (show D.E.beginAt j=D.E.beginAt i by omega)
  subst j
  exact (Nat.lt_irrefl _) earlier

variable (D) in
structure Profile (X : Type) where
  signs : Table X
  fields : Entries I X
  reads : D.E.Reads signs fields
  scale : Scales
  ref : I → Nat
  accurate : ∀ i, i ∈ D.keys → D.valid i → D.E.general i →
    D.E.terminal i=false ∧ D.E.start i+scale.K ≤ ref i ∧
    ref i ≤ D.E.hit i ∧ D.E.hit i ≤ ref i+scale.c

namespace Profile
variable (p : D.Profile X) (L : Limits) (A : Tape K)

/-- The earlier-survivor part of §22.4. It depends only on the
cutoff, factual earlier data and a range about the reference. -/
def Veto (i j : I) : Prop :=
    D.E.beginAt j<D.E.beginAt i ∧ D.E.general j ∧
    D.E.start j+p.scale.K ≤ D.E.start i+p.scale.a+2 ∧
    p.ref j ≤ D.E.start i+p.scale.a ∧ D.E.start i ≤ p.ref j+p.scale.c+2 ∧
    D.E.Survives j (D.E.start i-p.scale.lag)

structure Launch (i : I) (a : Answer K S) : Prop where
  member : i ∈ D.keys
  valid : D.valid i
  fits : D.E.Fits p.fields i
  time : D.E.Timely i
  weak : D.E.role i=.slot → D.E.terminal i=false → D.E.weak i
  strong : ∀ j, D.E.adjacent i j → ¬D.E.weak j
  earlier : D.E.CheckPast p.signs p.fields i
  later : D.E.CheckFuture p.signs p.fields i
  receipt : (D.action i).run L A=some a
  sender : D.E.role i=.visit → ∀ j, ¬p.Veto i j

variable {p L A}

theorem Launch.ready (r : p.Launch L A i a) : D.Ready L A i a :=
  ⟨r.member,r.valid,p.reads.eligible r.fits r.time r.weak r.strong r.earlier r.later,r.receipt⟩

theorem Launch.forces (r : p.Launch L A i a)
    (q : D.Quiet L A (D.E.beginAt i)) : first L A D.queue=some (i,a) := by
  apply r.ready.force q
  intro v j b w earlier gen hit
  obtain ⟨nonterm,reserve,minB,maxB⟩ := p.accurate _ w.member w.valid gen
  apply r.sender v j
  refine ⟨earlier,gen,by omega,by omega,by omega,?_⟩
  let B : Book I := ⟨fun _ => D.E,fun _ => 0,fun _ => p.ref,p.scale⟩
  exact B.survival_at (e:=0) w.tests nonterm
    (show D.E.start i-p.scale.lag ≤ D.E.hit j by omega)
end Profile
end
end GSH.Pay.Board
