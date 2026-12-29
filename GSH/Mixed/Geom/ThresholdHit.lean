module

public import GSH.Mixed.Geom.ThresholdVisit

@[expose] public section

/-! Exact first counting visit for a single left incidence.
Arbitrary inserted payments still route to genuine sites. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section

variable {α M V Aux : Type} {p : Param} {U : GSH.Beacon.Tables p} {n b L : Nat}
  {D : GSH.Beacon.Ports U n} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {F : Almanac T R s C L (Record D M V b Aux)}
  {a a' c c' z z' : PortRef α M V D b Aux g.d}
  {t u v w l r : Incidence.Program α M V D b Aux g.d}
  {x y i j k q h₀ d i' j' : Nat}

open GSH.Dispatch
variable {E : Type} {K : Dispatch.Service T p}
    {P : Pinning.Config E K.n K.τ}
    {S : Station K P} {I : Type} {num step : Int}
    {reg : Pilot.Registry I num S.F.N}

open Journal
variable {π π' : Journal α M (Record D M V b Aux) g.d}
namespace Almanac


def uPoint (F : Almanac T R s C L (Record D M V b Aux))
    (S : Station K P) (t : Incidence.Program α M V D b Aux g.d) (i : Nat) :=
  i+F.uSkip S t i-1

def uExpected (F : Almanac T R s C L (Record D M V b Aux))
    (S : Station K P) (π : Journal α M (Record D M V b Aux) g.d) (i : Nat) :=
  upcoming (F.changed π) (F.uPoint S (erase π) i)

theorem uPoint_span (S : Station K P) (t : Incidence.Program α M V D b Aux g.d) (i : Nat) :
    i≤F.uPoint S t i ∧ F.uPoint S t i+1=i+F.uSkip S t i ∧ F.uPoint S t i≤i+4*s.δ := by
  have := F.space.align
  have := F.space.large
  have := s.enough
  have := s.large
  have := shift_bound (L:=L) t i
  unfold uPoint uSkip extra
  split <;> omega

theorem uPoint_before (ready : F.uReady S t i) :
    F.uPoint S t i<F.uFirst S t i := by
  have := (F.u_bound S ready).1
  have := uPoint_span (F:=F) S t i
  omega

theorem uCounts (ready : F.uReady S (erase π) i)
    (visit : Attend (F.changed π) (F.uExpected S π i)) :
    F.Counts π (F.uFirst S (erase π) i) (F.uExpected S π i) := by
  let k := F.uPoint S (erase π) i
  have early : k<F.uFirst S (erase π) i := uPoint_before ready
  have low : k+1≤F.uExpected S π i := by
    have e : min (k+1) (F.changed π).bound≤F.uExpected S π i := upcoming_min _ _
    have := visit.1
    omega
  have ge : F.uFirst S (erase π) i≤F.uExpected S π i := by
    change F.uPoint S (erase π) i+1≤_ at low
    rw [(uPoint_span (F:=F) S (erase π) i).2.1] at low
    exact (search _ _ _).least _ low visit.1 visit.alive.2
  refine ⟨ready.1,visit,ge,?_⟩
  rintro ⟨x,m,n,p⟩
  exact Nat.not_lt_of_ge (upcoming_first (show k<x by omega) p) n

end Almanac
end
end GSH.Mixed.Cold
