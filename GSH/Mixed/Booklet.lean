module

public import GSH.Mixed.LastBound
public import GSH.Beacon.Ordinary

@[expose] public section

/-!
Chapter 22. Actual enumeration of an episode. Index zero
is the installed place, occupied or absent. Each subsequent
index denotes the prefix of the ordered tape one shorter
than that index. Only an occupied place contributes a
forecast or column. In particular an unoccupied place is
not a high which can challenge an earlier prediction.

At a possible arrival x, the payment precedes the opening
at x. The opening at x has index x+1. All three successive
times at one gap have the same visit count.
-/
set_option autoImplicit false
namespace GSH.Mixed.Hot
open GSH.Pay GSH.Control GSH.Beacon PacketSpec
open scoped Classical
noncomputable section
variable {p : Param} {K U V : Type}

structure FrameTimes where
  near : Nat
  terminal : Nat
  mature : Nat
  delay : Nat
  lag : 0 < delay
  room : terminal+near<mature

def issue (i : Nat) := 2*i+1

def applyAt (x : Nat) := 2*x+2

theorem issue_lt {i j : Nat} : issue i<issue j ↔ i<j := by unfold issue;omega
theorem before_apply {i x : Nat} : issue i<applyAt x ↔ i≤x := by unfold issue applyAt;omega
theorem apply_early {x y : Nat} : applyAt x<applyAt y ↔ x<y := by unfold applyAt;omega

/-- Whether the candidate can apply is not consulted for either
comparison. A late installation challenge need not know the result
of the next episode. -/
structure Opening (p : Param) where
  present : Prop
  isSlot : Prop
  last : Nat
  row : Beacon.Past p
  life : Nat
  column : Beacon.Future p
  weak : Prop

structure Request (K U V : Type) where
  valid : Prop
  pos : Nat
  general : Bool
  terminal : Bool
  order : Offer K U
  correction : V

structure Booklet (p : Param) (K U V : Type) where
  size : Nat
  clock : Nat → Nat
  ordered : ∀ {i j}, i≤j → clock i≤clock j
  notice : Nat → Opening p
  request : Nat → Request K U V
  defaultCharge : V
  forward : ∀ i, i≤(notice i).last
  plain : ∀ i, ¬(notice i).isSlot → (notice i).last=i
  nonempty : ∀ i, (notice i).isSlot → (notice i).present
  installed : ¬(notice 0).isSlot
  apart : ∀ {i j}, i<j → (notice i).isSlot → (notice j).isSlot → (notice i).last<j

namespace Booklet
variable (B : Booklet p K U V) (A : FrameTimes) (T : Beacon.Tables p)

def kind (i : Nat) :=
  if i=0 then Role.old else if (B.notice i).isSlot then .slot else .visit

@[simp] theorem kind_zero : B.kind 0=.old := ite_eq_left rfl

@[simp] theorem old {i : Nat} : B.kind i=.old ↔ i=0 := by
  unfold kind
  split <;> simp_all
  split <;> simp

@[simp] theorem slot {i : Nat} : B.kind i=.slot ↔ (B.notice i).isSlot := by
  by_cases h : i=0
  · subst i;simp [B.installed]
  · simp [kind,h]

@[simp] theorem visit {i : Nat} :
    B.kind i=.visit ↔ i≠0 ∧ ¬(B.notice i).isSlot := by
  unfold kind
  split <;> simp_all

def line (i : Nat) := (B.clock (B.notice i).last+(B.notice i).life,
    (B.notice i).present,(B.notice i).row)

def ear (i : Nat) := (B.clock i,(B.notice i).present,(B.notice i).column)

def predicts (r : Nat × Prop × Beacon.Past p)
    (c : Nat × Prop × Beacon.Future p) :=
  r.2.1 ∧ (c.2.1 → c.1≤r.1 ∧ Beacon.Signed T r.2.2 c.2.2)

def episode : Episode Nat where
  K := A.near
  T := A.terminal
  H := A.mature
  large := A.room
  stop := applyAt B.size
  block t := B.clock (t/2)
  monotone := fun _ => B.ordered (by omega)
  beginAt := issue
  finish i := issue (B.notice i).last
  role := B.kind
  hits i := applyAt (B.request i).pos
  general i := (B.request i).general
  terminal i := (B.request i).terminal
  ordered := by
    intro i
    have := B.forward i
    unfold issue;omega
  distinct := by unfold issue; intros;omega
  first := by
    intro i j h o
    have := issue_lt.mp h
    have := B.old.mp o
    omega
  point := by
    intro i h
    rw [B.plain _ (fun k => h (B.slot.mpr k))]
  pairwise := fun e a b => issue_lt.mpr (B.apart (issue_lt.mp e) (B.slot.mp a) (B.slot.mp b))
  weak i := (B.notice i).weak
  predicts i j := predicts T (B.line i) (B.ear j)
  past j i := ¬predicts T (B.line i) (B.ear j)
  opposed := fun sign no => no sign

@[simp] theorem issue_block (i : Nat) : (B.episode A T).block (issue i)=B.clock i := by
  change B.clock ((2*i+1)/2)=_
  congr 1;omega

@[simp] theorem application_block (n : Nat) :
    (B.episode A T).block (applyAt n)=B.clock (n+1) := by
  change B.clock ((2*n+2)/2)=_
  congr 1;omega

@[simp] theorem start (i : Nat) :
    (B.episode A T).start i=B.clock i := B.issue_block _ _ _

@[simp] theorem finish (i : Nat) :
    (B.episode A T).last i=B.clock (B.notice i).last := B.issue_block _ _ _

@[simp] theorem hits (i : Nat) :
    (B.episode A T).hit i=B.clock ((B.request i).pos+1) := B.application_block _ _ _

def contest (i j : Nat) := decide ((B.request i).pos ≤ (B.request j).pos)

def names := (List.range (B.size+1)).mergeSort B.contest

@[simp] theorem in_names (i : Nat) : i ∈ B.names ↔ i≤B.size := by
  rw [names,List.mem_mergeSort,List.mem_range]
  omega

def valid (i : Nat) :=
  (B.notice i).present ∧ (B.request i).valid ∧ (B.episode A T).Timely i

def board : Board Nat K U where
  E := B.episode A T
  keys := B.names
  order := by
    apply (List.pairwise_mergeSort (le:=B.contest) ?_ ?_ _).imp
    · intro i j h
      change applyAt _ ≤ applyAt _
      have : (B.request i).pos ≤ (B.request j).pos := of_decide_eq_true h
      unfold applyAt
      omega
    · simp only [contest,decide_eq_true_eq];intros;omega
    · simp only [contest,Bool.or_eq_true,decide_eq_true_eq];intros;omega
  action i := (B.request i).order
  valid := B.valid A T

def page : Page Nat K U V where
  ledger := B.board A T
  pos i := (B.request i).pos
  correction i := (B.request i).correction
  closing := B.defaultCharge

end Booklet
end
end GSH.Mixed.Hot

