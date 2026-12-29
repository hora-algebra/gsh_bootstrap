module

public import GSH.Mixed.Geom.HorizonOpening

@[expose] public section

/-! Transfer of weak qualification for every low slot following
the high visit. Barren slots near the agreement need neither
opening reports nor literal identity of their left packet. -/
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
  {i j k q r m : Nat}

open Journal Hot
variable {t t' x y : Incidence.Program α M V D₀ b Aux g.d}

variable {J : Dispatching F} {E : Ledger F} {A : AuditCap α M (Record D₀ M V b Aux) g.d}
    {u : Start p M V} {d₀ : Bid p M V}
variable {B : Stored p M V} {r₀ : Claim p M V A}
    {X : Type} {phi : AnswerKey p M V A → Incidence.Program α M V D₀ b Aux g.d →
      Incidence.Program α M V D₀ b Aux g.d → X}

variable {S S₁ S₂ : RegisterState α M V D₀ b Aux g.d} {z₀ : Mandate p M V}

variable {a c z : PortRef α M V D₀ b Aux g.d}


variable {q' r' j' i' : Nat} {δ : Int}
    {a' c' z' : PortRef α M V D₀ b Aux g.d}
    {m₀ m₁ : Message p}

variable {l l' : Nat}

variable {lamp : GSH.Orbit.Lamp α} {Z : D₀.E.Coarse lamp.k}
    {σ : Echo U}


namespace Horizon
variable (h : Horizon E w v q q' j j' l l' r r')
include h

theorem full_move (old : a.Known L (erase w)) (new : a'.Known L (erase v))
    (e : MiddleShift a a' j j') (start : r≤a.output) :
    a.Shift a' r r' := by
  obtain ⟨x,hit,f⟩ := h.part.known old start
  have eq := hit.same new F.length_pos
    (by have := h.align;have := e.output;have := f.output;omega)
  subst x
  exact f

theorem pilot (old : a.Own c L (erase w)) (new : a'.Own c' L (erase v))
    (pos : q<a.output) (pos' : q'<a'.output)
    (e : MiddleShift a a' j j') (f : MiddleShift c c' j j')
    (pass : E.pilot.Qualified E.radius w a.output) :
    E.pilot.Qualified E.radius v a'.output := by
  have high : block (F.changed w) q≤block (F.changed w) c.output :=
    (F.changed w).label_mono (Nat.le_trans (Nat.le_of_lt pos) old.order)
  have far : block (F.changed w) q+E.times.near<block (F.changed w) a.output := by
    exact Nat.lt_of_not_ge fun early => h.old.barren _ _ old early (by omega) pass
  have start := h.laterSlot old far
  have finish := Nat.le_trans start old.order
  have ea := h.full_move old.start.1 new.start.1 e start
  have ec := h.full_move old.end_known new.end_known f finish
  rw [E.pilot.actual _ h.old.ok old] at pass
  rw [E.pilot.actual _ h.new.ok new]
  obtain ⟨p₀,prev,next,last⟩ := pass
  refine ⟨?_,h.previous_test pos pos' e.output ?_ prev,
    h.following_test finish old new ea ec next,?_⟩
  · obtain ⟨B,Z,k⟩ := h.old.tuned
    rw [k] at p₀ ⊢
    obtain ⟨a₀,c₀⟩ := (F.reports (B:=B) Z _ old).mp p₀
    exact (F.reports (B:=B) Z _ new).mpr
      ⟨h.open_report pos pos' ea far a₀,h.part.closes h.size old.end_known finish ec c₀⟩
  · rw [old.blend F.length_pos,new.blend F.length_pos]
    exact (e.recipe f).1
  have lim := old.owned.order.2
  rw [erase_head] at lim
  have := h.part.offset finish (Nat.le_trans finish lim) ec.output h.part.size
  omega

end Horizon
end
end GSH.Mixed.Cold

