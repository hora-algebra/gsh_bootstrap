module

public import GSH.PortRight.Cut

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {A M V Aux : Type} {g : RawScale} {R : Raw A g}
    {C : Code A M} {s : GSH.Sites.Scale} {L n b : Nat}
    {p : Param} {U : GSH.Beacon.Tables p} {D : GSH.Beacon.Ports U n}
    {T : Action A M V}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {J : Dispatching F} {E : Ledger F}
    {a c z : PortRef A M V D b Aux g.d}
    {t t' x y v u : Incidence.Program A M V D b Aux g.d}
    {w : Journal A M (Record D M V b Aux) g.d}
    {i j k l m r q : Nat}
    {d : Bid p M V} {o : Ticket p M V}

open Journal Hot

open GSH.Bidding
variable {S S₁ : RegisterState A M V D b Aux g.d}
    {A₀ A₁ : Solicits p} {δ δ' : Int}
    {h : Replacement p} {m₀ : Mandate p M V}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {W : Lens} {y₀ q₀ r₀ : Int} {brief : Option Int}
    {cut : Nat} {t₀ : Int}


namespace PortRight
open PortFront
open PortLift Dossier PortProbe Bulletin PortPack
variable {v₀ v₁ v₂ : V}

variable {u₀ u₁ rest : Incidence.Program A M V D b Aux g.d}
    {k₀ k₁ : Nat} {ω : Incidence.Closing D M V} {π : LowPlan p M V}
    {name : VName p}

namespace Actual
variable (e : Actual J E W a c l u₀ u₁ rest k ω v₀ v₂ S x y i)
include e


theorem terminal (done : Through rest) : Through (x++y) := by
  have count : seals (x++y)=1 := by
    have t := congrArg seals e.text
    simp only [write_erase,seals_append,e.parallel.right.2,done.count,e.at_stage.clear] at t ⊢
    omega
  have h := Tape.through (show 0<seals (x++y) by omega)
  rw [alone.mp e.at_stage.one] at h
  exact h

theorem fewer
    (charge : F.stop (u₀++rest)≤
      (F.line (u₀++rest)).chart.step (headAt u₀+Tape.prospect s k rest) p.L.d) :
    let P := F.line (erase (S.script (x++y)))
    P.pick c.output<P.bound → P.Fewer (P.pick c.output) p.L.d P.bound := by
  rw [e.text]; dsimp only
  intro h
  rw [e.real] at h ⊢
  change min _ (F.stop _) < F.stop _ at h
  rw [Nat.min_eq_left (by omega)]
  apply ((F.line _).fewer_iff (Nat.le_refl _)).mpr
  exact Nat.le_of_not_gt fun bad =>
    Nat.not_lt_of_ge charge (e.parallel.bounded (Nat.le_refl _) (Nat.le_refl _) bad)

theorem settleEnd (kit : Window J E W B Z l)
    (cmd : Prepared E l (u₀++rest) (headAt u₀) k ω π v₁)
    (goal : π.target=none)
    (done : Through rest)
    (charge : F.stop (u₀++rest)≤
      (F.line (u₀++rest)).chart.step (headAt u₀+Tape.prospect s k rest) p.L.d)
    (room : p.L.d+23≤E.times.terminal) : v₀=v₁ := by
  have target : c.saved.right.packet.plan.target=none := by rw [e.loaded,cmd.plan,goal]
  have r := e.toPortIssue.finishV e.writes target (e.terminal done) (e.fewer charge) room
  obtain ⟨_,paid⟩ := e.soft r kit.safe kit.wide (e.readied kit cmd (Same.self ..))
  have f : (taskV c).mode=Pay.Mode.terminalV := by rw [taskV,LowPlan.goal,target];rfl
  rw [e.amount,paid.terminal kit.safe.laws f,e.loaded,cmd.value]

end Actual

end PortRight
end
end GSH.Mixed.Cold

