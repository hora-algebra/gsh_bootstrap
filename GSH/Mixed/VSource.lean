module

public import GSH.Mixed.CountV

@[expose] public section

/-!
The V proposal carries its literal post packet and the actual
product from the opening up to the designated counting site.
For a missed post, the same expression absorbs all remaining
steps during terminal evaluation.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Incidence GSH.Mixed.PacketSpec
variable {p : Param} {U : GSH.Beacon.Tables p} {n b : Nat}
  {D₀ : GSH.Beacon.Ports U n} {Aux : Type}
  {T : Action α M V} {R : Raw α g} {C : Code α M}
  {F : Almanac T R s C L (Record D₀ M V b Aux)}
  {w v : Journal α M (Record D₀ M V b Aux) g.d}
  {a c z : PortRef α M V D₀ b Aux g.d}
  {i j k q r m : Nat}

open GSH.Dispatch Journal
variable {H E : Type} {K : Dispatch.Service T p}
    {P : Pinning.Config E K.n K.τ}
    {S : Station K P} {I : Type} {num step : Int}
    {reg : Pilot.Registry I num S.F.N}
    {t t' : Incidence.Program α M V D₀ b Aux g.d}

def ticketV (K : Dispatch.Service T p) (x : V) (pre : M)
    (r : RightPacket p M V) : Ticket p M V :=
  ⟨.low r.plan 0 r.plan.goal,settleDebt K x r.y pre⟩

def billV (K : Dispatch.Service T p) (x : V) (pre : M)
    (yes : Prop) (minV : Nat) (r : RightPacket p M V) :=
  if yes ∧ r.plan.fresh minV then some (ticketV K x pre r) else none

namespace Almanac
variable (F) (S : Station K P) (reg : Pilot.Registry I num S.F.N) (step : Int)
  (minV : Nat)

def askV (w : Journal α M (Record D₀ M V b Aux) g.d) (i j : Nat) :
    RightPacket p M V → Option (Ticket p M V) :=
  billV K (F.debit S reg step (erase w) i) (prod T (between (erase w) i j))
    (F.vArrives w i j) minV

theorem v_ask (ready : West.Ready S s step) :
    Arc (F.askV S reg step minV) :=
  (((F.debit_marked S reg step ready).left.two (Arc.product T F.hm)
    (billV K)).erase.two F.v_arrives (fun f yes => f yes minV))

variable {F S step minV} {reg : Pilot.Registry I num S.F.N}
    {o o' : Ticket p M V} {rec₀ : RightPacket p M V}

theorem v_valid (h : F.askV S reg step minV w i j rec₀=some o) :
    F.vArrives w i j :=
  by
    unfold askV billV at h;split at h
    · next k => exact k.1
    contradiction

theorem v_unique (u : a.Own c L (erase w))
    (x : F.askV S reg step minV w a.output j rec₀=some o)
    (y : F.askV S reg step minV w a.output k rec₀=some o') : j=k :=
  ((v_spec u).mp (v_valid x)).2.symm.trans ((v_spec u).mp (v_valid y)).2

theorem v_transfer (ready : West.Ready S s step) (h : CommonSite F r w v q)
    (u : a.Own c L (erase w)) (after : r≤a.output)
    (old : block (F.changed w) a.output + 22 ≤ block (F.changed w) q)
    (lo : a.output≤j) (le : j≤q)
    (x : F.askV S reg step minV w a.output j rec₀=some o) :
    F.askV S reg step minV v a.output j rec₀=some o := by
  have early := Nat.lt_of_le_of_lt u.order (h.resolved u after old)
  rw [askV,h.debit (reg:=reg) ready u.start.1 early,
    same_interval (h.same.shorter le) lo,propext (h.same_arrival (j:=j) u after old)] at x
  exact x

end Almanac
end
end GSH.Mixed.Cold
