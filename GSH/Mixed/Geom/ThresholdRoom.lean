module

public import GSH.Mixed.Geom.ThresholdInTime

@[expose] public section

/-! Producing a timely visit from either a known later visit or
a guaranteed cost horizon, including an arbitrary prehistory. -/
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


theorem u_behind (ready : F.uReady S (erase π) i)
    (late : F.uFirst S (erase π) i≤q) (seen : Attend (F.changed π) q) :
    F.uArrives S π i (F.uExpected S π i) ∧ F.uExpected S π i≤q := by
  have pos := Nat.lt_of_lt_of_le (uPoint_before ready) late
  have le : F.uExpected S π i≤q := upcoming_first pos seen
  have attends : Attend (F.changed π) (F.uExpected S π i) :=
    ⟨Nat.lt_of_le_of_lt le seen.1,_,rfl⟩
  exact ⟨⟨ready,uCounts ready attends⟩,le⟩

theorem u_inward (ready : F.uReady S (erase π) i)
    (far : (F.line (erase π)).clock s.δ i+104*s.δ<(F.line (erase π)).clock s.δ q) :
    F.uArrives S π i (F.uExpected S π i) ∧ F.uExpected S π i<q := by
  have span := uPoint_span (F:=F) S (erase π) i
  have bound := (F.line (erase π)).at_most s.δ span.1
  obtain ⟨hit,_,lt⟩ := upcoming_hit (F:=F) (π:=π) ready.1
    (i:=F.uPoint S (erase π) i) (q:=q) (by omega)
  exact ⟨⟨ready,uCounts ready hit⟩,lt⟩

theorem u_present (ready : F.uReady S (erase π) i) (pending : Pending π x)
    (early : x≤i)
    (far : (F.line (erase π)).clock s.δ i+104*s.δ<(F.line (erase π)).clock s.δ q) :
    ∃ j, F.uTimely S π i j ∧ j<q ∧ block (F.changed π) j≤block (F.changed π) i+22 ∧
      (F.line (erase π)).clock s.δ j≤(F.line (erase π)).clock s.δ i+104*s.δ := by
  obtain ⟨hit,lt⟩ := u_inward ready far
  exact ⟨_,hit.timely pending early,lt,hit.blocks pending early,hit.charge⟩

end Almanac
end
end GSH.Mixed.Cold
