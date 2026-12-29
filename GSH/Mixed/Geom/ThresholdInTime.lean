module

public import GSH.Mixed.Geom.ThresholdHit

@[expose] public section

/-! Uniform charge for the first counting visit. From the
unshortened end of the already paid part of a journal to this
visit the journal has no new appointments. -/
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


theorem uArrives.expected (hit : F.uArrives S π i j) :
    F.uExpected S π i=j := by
  have earlier := Nat.lt_of_lt_of_le (uPoint_before hit.1) hit.2.2.2.1
  have le : F.uExpected S π i≤j := upcoming_first earlier hit.2.2.1
  have attends : Attend (F.changed π) (F.uExpected S π i) :=
    ⟨Nat.lt_of_le_of_lt le hit.2.2.1.1,_,rfl⟩
  exact (uCounts hit.1 attends).unique hit.2

theorem uArrives.charge (hit : F.uArrives S π i j) :
    (F.line (erase π)).clock s.δ j≤(F.line (erase π)).clock s.δ i+104*s.δ := by
  have b := upcoming_cost (F:=F) hit.1.1 (F.uPoint S (erase π) i)
  rw [←show F.uExpected S π i=upcoming (F.changed π) (F.uPoint S (erase π) i) from rfl,
    hit.expected,changed,Journal.cost,Journal.cost] at b
  have len := uPoint_span (F:=F) S (erase π) i
  have := (F.line (erase π)).at_most s.δ len.1
  omega

theorem uArrives.blocks (hit : F.uArrives S π i j) (pending : Pending π x)
    (early : x≤i) :
    block (F.changed π) j≤block (F.changed π) i+22 := by
  have len := uPoint_span (F:=F) S (erase π) i
  have low := pending.short F hit.1.1 early (j:=F.uPoint S (erase π) i) (by omega)
  have pos := (F.changed π).visit (f:=(F.changed π).pick 0)
    (i:=block (F.changed π) (F.uPoint S (erase π) i)) hit.expected hit.2.2.1.1
  change block (F.changed π) j=_ at pos
  omega

theorem uArrives.timely (hit : F.uArrives S π i j) (pending : Pending π x)
    (early : x≤i) : F.uTimely S π i j :=
  ⟨hit,by have := hit.blocks pending early;omega,by have := hit.charge;omega⟩

end Almanac
end
end GSH.Mixed.Cold
