module

public import GSH.PortRight.End
public import GSH.Mixed.VShape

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


theorem reached (address : VAddress F u₀ rest k q m name) (live : q<F.stop (u₀++rest)) :
    (F.line (u₁++rest)).pick c.output=headAt u₁+Tape.prospect s k rest ∧
    (F.line (u₁++rest)).pick c.output<F.stop (u₁++rest) ∧
    (F.line (u₁++rest)).site (headAt u₁+Tape.prospect s k rest) ∧
    (F.line (u₁++rest)).post (headAt u₁+Tape.prospect s k rest) := by
  have room := e.parallel.stop
  have early := address.early
  have lt : headAt u₁+Tape.prospect s k rest<F.stop (u₁++rest) := by omega
  have picked := e.real.trans (Nat.min_eq_left (Nat.le_of_lt lt))
  have on := picked.symm ▸ lt
  refine ⟨picked,on,?_,?_⟩
  · rw [←picked]
    exact (search _ _ _).yes on
  rw [←picked]
  exact (e.known.post e.parallel.new on).2.2 e.writes

theorem move (address : VAddress F u₀ rest k q m name)
    (live : q<F.stop (u₀++rest))
    (target : c.saved.right.packet.plan.target=some name)
    (fresh : J.minV≤m) (enough : E.times.near+E.times.delay≤m) :
    Request J E S (x++y) a c i (vstart F (S.script (x++y)) c)
      (q-headAt u₀+headAt u₁) (taskV c) c.saved.right.packet.y := by
  obtain ⟨picked,on,site,_⟩ := e.reached address live
  have seen : (F.line (erase (S.script (x++y)))).pick c.output<
      (F.changed (S.script (x++y))).bound := by
    change _ < F.stop (erase (S.script (x++y)))
    rw [e.text];exact on
  refine e.toPortIssue.moveV e.writes target seen ?_ fresh enough
  change (F.line (u₁++rest)).pick c.output<(F.line (u₁++rest)).bound at on
  rw [vstart,portPost,e.text,ite_eq_left on,picked]
  exact address.there e.parallel site

end Actual

end PortRight
end
end GSH.Mixed.Cold

