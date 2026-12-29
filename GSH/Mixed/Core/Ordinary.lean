module

public import GSH.Mixed.Core.Orders
public import GSH.Mixed.Core.SignedTable

@[expose] public section

/-!
The ordinary opposition table from §19.3 with finite expiration
and unconditional rows at installation. Application candidates are
compared even when one of the two applications will fail.
-/
set_option autoImplicit false
namespace GSH.Control
open GSH.Forecast
variable {I X : Type}

structure Entries (I X : Type) where
  row : I → Row X
  column : I → Column X
  left : I → Nat -- remaining inclusive lifetime, counted from row finish

namespace Episode
variable (E : Episode I) (T : Table X) (r : Entries I X)

def active (i j : I) : Prop := E.start j ≤ E.last i + r.left i

def forecast (i j : I) : Prop := E.active r i j ∧ T.signed (r.row i) (r.column j)

def compile : Episode I := {E with
  predicts := E.forecast T r
  past := fun j i => ¬ E.forecast T r i j
  opposed := fun requested refusal => refusal requested }

structure Reads : Prop where
  row : ∀ i j, E.predicts i j ↔ E.forecast T r i j
  col : ∀ i j, E.past j i ↔ ¬E.forecast T r i j

theorem compiled : (E.compile T r).Reads T r :=
  ⟨fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩

/-- Only the opening block and an earlier row's own finish enter
this check. A request for either kind of mixed comparison uses the
same distance from the earlier finish to the later opening. -/
def bypass (i j : I) : Prop :=
  ((E.role i=.slot ∧ E.role j=.visit) ∨ (E.role i=.visit ∧ E.role j=.slot)) ∧
    E.start j ≤ E.last i+E.K

theorem past_near {i j : I} (order : E.finish i < E.beginAt j) :
    E.near i j ↔ E.bypass i j := by
  have earlier : E.start i ≤ E.last i := E.monotone (E.ordered i)
  have middle : E.last i ≤ E.start j := E.monotone (Nat.le_of_lt order)
  have later : E.start j ≤ E.last j := E.monotone (E.ordered j)
  constructor
  · rintro (⟨a,b,h,_⟩|⟨a,b,_,h⟩)
    · exact ⟨Or.inr ⟨a,b⟩,by omega⟩
    · exact ⟨Or.inl ⟨b,a⟩,h⟩
  · rintro ⟨(⟨a,b⟩|⟨a,b⟩),h⟩
    · exact Or.inr ⟨b,a,by omega,h⟩
    · have same : E.last i=E.start i := by
        unfold last start
        rw [E.point i (by rw [a]; decide)]
      exact Or.inl ⟨a,b,by omega,by omega⟩

/-- Entries of a queue-level range test. Later candidates can
also be required to avoid additional noncompetitive raw rows.
Those restrictions do not enter the proof of opposition. -/
def CheckPast (j : I) : Prop :=
  ∀ i, E.finish i<E.beginAt j → ¬E.bypass i j → E.active r i j →
    ¬T.signed (r.row i) (r.column j)

def CheckFuture (i : I) : Prop :=
  ∀ j, E.finish i < E.beginAt j → E.beginAt j < E.hits i →
    ¬E.bypass i j → ¬E.skip i j → T.signed (r.row i) (r.column j)

def Fits (i : I) : Prop := E.hit i ≤ E.last i + r.left i

namespace Reads
variable {E T r} (data : E.Reads T r)
include data

theorem past {j : I} : E.CheckPast T r j ↔
    ∀ i, E.finish i<E.beginAt j → ¬E.near i j → E.past j i := by
  constructor
  · intro good i before far
    apply (data.col i j).mpr
    rintro ⟨active,signed⟩
    exact good i before (fun h => far ((E.past_near before).mpr h)) active signed
  · intro ok i before far active signed
    exact (data.col _ _).mp (ok i before (fun h => far ((E.past_near before).mp h)))
      ⟨active,signed⟩

theorem future {i : I} (within : E.Fits r i) : E.CheckFuture T r i ↔ E.Tests i := by
  constructor
  · intro good j lo hi far require
    have still : E.start j ≤ E.hit i := E.monotone (Nat.le_of_lt hi)
    exact (data.row _ _).mpr ⟨Nat.le_trans still within,
      good _ lo hi (fun h => far ((E.past_near lo).mpr h)) require⟩
  · intro tests j lo hi far require
    exact ((data.row _ _).mp
      (tests _ lo hi (fun h => far ((E.past_near lo).mp h)) require)).2

theorem eligible {i : I} (within : E.Fits r i)
    (time : E.Timely i)
    (weak : E.role i=.slot → E.terminal i=false → E.weak i)
    (strong : ∀ j, E.adjacent i j → ¬ E.weak j)
    (earlier : E.CheckPast T r i) (later : E.CheckFuture T r i) :
    E.Wins i :=
  ⟨⟨data.past.mp earlier,weak,strong⟩,time,(data.future within).mp later⟩
end Reads
end Episode
end GSH.Control
