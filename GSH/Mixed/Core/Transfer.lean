module

public import GSH.Mixed.Core.Replay
public import GSH.Mixed.Core.Orders

@[expose] public section

/-!
Transfer of a winning request as an installed owner, Sections 26.4–5.
There need not be agreement of earlier list-based tests. Only future
columns, the continuing prediction on them, remaining geometry,
effect, and the actual usable part of the cache are required.
-/
set_option autoImplicit false
namespace GSH.Control.Episode
variable {I J : Type} (E : Episode I) (F : Episode J)

/-- Every later column in the forced episode has the same column on
the old suffix between issue and the eventual payment. A fresh
original order must be past its near interval. The last-incomplete-
block convention must be preserved. -/
structure Suffix (i : I) (j : J) where
  map : J → I
  after : ∀ y, F.finish j < F.beginAt y → F.beginAt y < F.hits j →
    E.finish i < E.beginAt (map y)
  before : ∀ y, F.finish j < F.beginAt y → F.beginAt y < F.hits j →
    E.beginAt (map y) < E.hits i
  remote : ∀ y, F.finish j < F.beginAt y → F.beginAt y < F.hits j →
    E.role i = .old ∨ E.last i + E.K < E.start (map y)
  column : ∀ y, F.finish j < F.beginAt y → F.beginAt y < F.hits j →
    E.role (map y) = F.role y
  sameBlock : ∀ y, F.finish j < F.beginAt y → F.beginAt y < F.hits j →
    E.hit i = E.start (map y) → F.hit j = F.start y
  terminal : E.terminal i = F.terminal j
  general : E.general i = F.general j
  prediction : ∀ y, F.finish j < F.beginAt y → F.beginAt y < F.hits j →
    E.predicts i (map y) → F.predicts j y

theorem outside {i x : I}
    (wide : E.role i = .old ∨ E.last i + E.K < E.start x) : ¬ E.near i x := by
  have le : E.start i ≤ E.last i := E.monotone (E.ordered i)
  rintro (⟨h,_,a,_⟩|⟨_,h,_,a⟩) <;>
    rcases wide with p|q <;> first | omega | rw [h] at p; contradiction

theorem carried_tests {i : I} {j : J} (w : E.Wins i) (s : E.Suffix F i j) :
    F.Tests j := by
  intro y earlier later _ launch
  apply s.prediction y earlier later
  apply w.tests _ (s.after _ earlier later) (s.before _ earlier later)
    (E.outside (s.remote _ earlier later))
  rintro ⟨h,omitted⟩
  apply launch
  rw [s.column _ earlier later] at h
  refine ⟨h,?_⟩
  rcases omitted with hard|⟨changed,block⟩
  · exact Or.inl (s.terminal ▸ hard)
  · exact Or.inr ⟨s.general ▸ changed,s.sameBlock _ earlier later block⟩

theorem permitted {i : I} (old : E.role i = .old) : E.Allowed i := by
  refine ⟨?_,?_,?_⟩
  · intro j earlier _
    have e := E.ordered j
    exact False.elim (E.first (by omega : E.beginAt j < E.beginAt i) old)
  · intro slot _; rw [old] at slot; contradiction
  · intro j h
    have := h.1
    rw [old] at this; contradiction

/-- The first intervention result does not rely on any fresh test
being identical on the two earlier lists. -/
theorem resumes {i : I} {j : J} (w : E.Wins i) (s : E.Suffix F i j)
    (issued : F.role j = .old)
    (early : F.finish j < F.hits j) (ending : F.hits j ≤ F.stop)
    (duration : F.terminal j →
      F.block F.stop - F.start j ≤ E.block E.stop - E.start i ∧ E.T ≤ F.T) :
    F.firstPay j := by
  apply F.installed _ issued
  refine ⟨F.permitted issued,⟨early,ending,?_,?_⟩,E.carried_tests F w s⟩
  · intro y; rw [issued] at y; contradiction
  · intro term
    obtain ⟨le,scale⟩ := duration term
    have := w.terminalShort (s.terminal.symm ▸ term)
    omega
end GSH.Control.Episode

namespace GSH.Pay
open GSH.Control
open scoped Classical

variable {I α S : Type}

/-- Data on one ordinary episode. The extra tests include the
actual rank, geometry, numerical and terminal restrictions not
already in Episode.Wins. No condition refers to whether some
competing request will succeed. -/
structure Board (I α S : Type) where
  E : Episode I
  keys : List I
  order : keys.Pairwise (fun i j => E.hits i ≤ E.hits j)
  action : I → Offer α S
  valid : I → Prop

namespace Board
variable (D : Board I α S)

noncomputable def pending : List I → List (I × Offer α S)
  | [] => []
  | i::xs =>
    if D.E.Wins i ∧ D.valid i then (i,D.action i) :: pending xs
    else pending xs

noncomputable def queue := D.pending D.keys

theorem won {L : Limits} {A : Tape α} {i : I} {r : Answer α S}
    (actual : first L A D.queue = some (i,r)) :
    D.E.Wins i ∧ D.valid i ∧ (D.action i).run L A = some r := by
  unfold queue at actual
  generalize D.keys = xs at actual
  induction xs with
  | nil => contradiction
  | cons j tail ih =>
    rw [pending] at actual
    split at actual
    · rename_i available
      rw [first] at actual
      cases hit : (D.action j).run L A with
      | none =>
        rw [hit] at actual
        exact ih actual
      | some u =>
        rw [hit] at actual
        cases actual
        exact ⟨available.1,available.2,hit⟩
    · exact ih actual

theorem paid {L : Limits} {A : Tape α} {i : I} {r : Answer α S}
    (firstPay : D.E.firstPay i) (present : i ∈ D.keys)
    (geometry : D.valid i) (effect : (D.action i).run L A = some r) :
    first L A D.queue = some (i,r) := by
  have ordered := D.order
  unfold queue
  generalize D.keys = xs at present ordered ⊢
  induction xs with
  | nil => contradiction
  | cons j tail ih =>
    obtain ⟨before,rest⟩ := List.pairwise_cons.mp ordered
    by_cases same : i=j
    · subst j
      simp [pending,firstPay.1,geometry,first,effect]
    have remaining := (List.mem_cons.mp present).resolve_left same
    have no : ¬ (D.E.Wins j ∧ D.valid j) := fun h =>
      same (firstPay.2 _ h.1 (before i remaining)).symm
    rw [pending, ite_eq_right no]
    exact ih remaining rest

end Board

/-- A carried payment on a new episode preserves the complete future
trace after its target. The application names can differ. The extra
geometric and non-cache predicates may disagree on every competing
application. The old offer keeps its action at and after its target.
An alternative transfer which suppresses only a failed installation
may use the more general proof via Program.after_crossing. -/
theorem carried_payment {L : Limits} {C : Program I α S}
    {D F : Board I α S} {x y : S} {A B : Tape α} {i j : I}
    {u : Answer α S} {w : Nat}
    (orig : C.queue x = D.queue) (transferred : C.queue y = F.queue)
    (winner : first L A D.queue = some (i,u))
    (columns : D.E.Suffix F.E i j) (issued : F.E.role j = .old)
    (early : F.E.finish j < F.E.hits j) (ending : F.E.hits j ≤ F.E.stop)
    (duration : F.E.terminal j →
      F.E.block F.E.stop - F.E.start j ≤ D.E.block D.E.stop - D.E.start i ∧ D.E.T ≤ F.E.T)
    (listed : j ∈ F.keys) (geometry : F.valid j) (same : D.action i = F.action j)
    (ok : Tape.Shared w A B) (safe : (D.action i).safe L w)
    (n : Nat) :
    first L B F.queue = some (j,u) ∧
    (C.run L (n+1) x A).events.tail = (C.run L (n+1) y B).events.tail ∧
    (C.run L (n+1) x A).output = (C.run L (n+1) y B).output := by
  obtain ⟨wins,_,effect⟩ := D.won winner
  have paid := D.E.resumes F.E wins columns issued early ending duration
  have moved : (F.action j).run L B = some u := by
    rw [←same,←Offer.agrees ok safe]; exact effect
  have target := F.paid paid listed geometry moved
  exact ⟨target,C.after_crossing L (orig.symm ▸ winner) (transferred.symm ▸ target) n⟩

end GSH.Pay
