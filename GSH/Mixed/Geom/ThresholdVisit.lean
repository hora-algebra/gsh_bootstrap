module

public import GSH.Mixed.Geom.WireSlot
public import GSH.Mixed.BlockLoad

@[expose] public section

/-! A visit following a given gap costs at most one step, even
on a shortened route. This bound also holds when the next full
visit has been clipped by the exclusive upper bound. -/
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


def upcoming (P : Line) (i : Nat) := Turn P (block P i)

theorem upcoming_min (P : Line) (i : Nat) : min (i+1) P.bound≤upcoming P i :=
  P.label_le.mp (Nat.le_refl _)

theorem upcoming_first {P : Line} (before : i<j) (hit : Attend P j) : upcoming P i≤j :=
  (blocks_later (Archive.before_visit hit before)).1

theorem upcoming_cost (ok : permitted L π) (i : Nat) :
    (F.changed π).clock s.δ (upcoming (F.changed π) i) ≤
      (F.changed π).clock s.δ i+100*s.δ := by
  let P := F.changed π
  change P.clock s.δ (upcoming P i)≤P.clock s.δ i+_
  unfold upcoming
  cases eq : block P i with
  | zero =>
    have a : P.clock s.δ (Turn P 0)≤P.clock s.δ 0+40*s.δ := P.wait_cost _ 0
    have := P.ordered s.δ (Nat.zero_le i)
    omega
  | succ k =>
    obtain ⟨early,live⟩ := blocks_later (show k<block P i by omega)
    have a : P.clock s.δ (Turn P k)≤P.clock s.δ i := P.ordered _ early
    have b : P.clock s.δ (Turn P (k+1))≤P.clock s.δ (Turn P k)+100*s.δ :=
      Archive.step_cost (F:=F) ok live.1
    omega


theorem upcoming_hit (ok : permitted L π)
    (far : (F.line (erase π)).clock s.δ i+100*s.δ<(F.line (erase π)).clock s.δ q) :
    let j := upcoming (F.changed π) i
    Attend (F.changed π) j ∧ i<j ∧ j<q := by
  let P := F.changed π
  let j := upcoming P i
  have a : P.clock s.δ j≤P.clock s.δ i+100*s.δ := upcoming_cost ok i
  have high : P.clock s.δ i+100*s.δ<P.clock s.δ q := by
    unfold P changed
    rw [Journal.cost,Journal.cost]
    exact far
  rw [GSH.Joining.frozen P q] at high
  have live : j<min q P.bound := Nat.lt_of_not_ge (fun e => by
    have := P.ordered s.δ e;omega)
  have low : min (i+1) P.bound≤j := upcoming_min P i
  exact ⟨⟨show j<P.bound by omega,block P i,rfl⟩,show i<j by omega,show j<q by omega⟩

end Almanac
end
end GSH.Mixed.Cold
