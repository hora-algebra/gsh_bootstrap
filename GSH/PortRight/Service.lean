module

public import GSH.PortRight.Supply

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

structure Window (J : Dispatching F) (E : Ledger F) (W : Lens)
    (B : GSH.Orbit.Lamp A) (Z : D.E.Coarse B.k) (l : Nat) : Prop where
  equipped : Equipped J E
  time : 3≤E.times.near
  safe : Safety E l (B:=B) Z
  wide : Almanac.Lit W F B Z

structure Actual (J : Dispatching F) (E : Ledger F) (W : Lens)
    (a c : PortRef A M V D b Aux g.d) (l : Nat)
    (u₀ u₁ rest : Incidence.Program A M V D b Aux g.d) (k : Nat)
    (ω : Incidence.Closing D M V) (v₀ v₂ : V)
    (S : RegisterState A M V D b Aux g.d)
    (x y : Incidence.Program A M V D b Aux g.d) (i : Nat) : Prop
    extends PortFront.Closing J E W a c l (u₁++rest) v₀ v₂ S x y i where
  parallel : LowParallel F u₀ u₁ rest k
  stage : Stage c u₁ rest k
  softLow : c.kind.hard=false
  loaded : c.saved.right=ω


namespace Actual
variable (e : Actual J E W a c l u₀ u₁ rest k ω v₀ v₂ S x y i)
include e


theorem writes : c.Writes := ⟨e.right,e.softLow⟩

theorem known : c.Known L (u₁++rest) := e.text ▸ e.opening.end_known

theorem readied (kit : Window J E W B Z l)
    (cmd : Prepared E l t (headAt u₀) k ω π v₁)
    (same : Same E t (u₀++rest) (headAt u₀) (budget p l E.radius)) :
    ReadyV E l (S.script (x++y)) c := by
  have late : Late F (erase (S.script (x++y))) (u₀++rest) c.output (headAt u₀) := by
    rw [e.text,e.stage.width]
    exact e.parallel.symm.late
  have seen := Landing.exact kit.equipped kit.time late (Cold.Pending.clear S.past _)
    e.toPortIssue.arm_order (budget p l E.radius)
  exact cmd.ready (same.bound seen) (by rw [e.stage.coord,e.stage.width];omega) e.loaded

theorem real :
    (F.line (u₁++rest)).pick c.output=
      min (headAt u₁+Tape.prospect s k rest) (F.stop (u₁++rest)) :=
  e.stage.picked e.parallel.new e.known _

end Actual

end PortRight
end
end GSH.Mixed.Cold

