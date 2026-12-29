module

public import GSH.Mixed.HorizonHH

@[expose] public section

/-! Visit ordinals at two corresponding points of a high agreement.
We allow arbitrary displacement at the source visit. -/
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

omit h in
private theorem count_next {P : Line} (u : Attend P i) (v : Attend P (P.next i)) :
    block P (P.next i)=block P i+1 := by
  obtain ⟨y,m,k⟩ := u
  have e : P.chart.step (P.pick 0) (m+1)=P.next i := by rw [Chart.step_succ,k];rfl
  unfold block
  rw [P.visit e v.1,P.visit k y]

omit h in
private theorem count_gap {P : Line} (u : Attend P q) (v : Attend P (P.next q))
    (start : q<i) (stop : i<P.next q) : block P i=block P q := by
  have lo : block P q≤block P i := P.label_mono (Nat.le_of_lt start)
  have := Archive.before_visit v stop
  have := count_next u v
  omega

theorem offset (x : q<i) (y : q'<i') (d : i+j'=i'+j) :
    block (F.changed w) i+block (F.changed v) q'=
    block (F.changed v) i'+block (F.changed w) q := by
  have := h.root
  rcases Nat.lt_or_ge i ((F.changed w).next q) with stop|start
  · rw [count_gap h.old.here h.roads.left x stop,
      count_gap h.new.here h.roads.right y (by omega),Nat.add_comm]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le start
  have e := h.roads.count k
  rw [show (F.changed v).next q'+k=i' by omega] at e
  have := count_next h.old.here h.roads.left
  have := count_next h.new.here h.roads.right
  omega

theorem strict (old : a.Known L (erase w)) (after : q≤a.output) : q<a.output := by
  obtain ⟨_,_,_,inst,_,_,_⟩ := Spot.installed (A:=F.actual _ h.old.ok) old
  have := inst.geometry
  have := F.space.facts
  exact Nat.lt_of_not_ge fun ge => inst.void (by omega) (by omega) h.old.here.alive.2

theorem translate (old : a.Known L (erase w)) (after : q≤a.output) :
    ∃ a', a'.Known L (erase v) ∧ MiddleShift a a' j j' ∧ q'<a'.output :=
  h.seals.strict old after h.new.ok h.new.here.alive.2

theorem laterSlot (own : a.Own c L (erase w))
    (far : block (F.changed w) q + E.times.near<block (F.changed w) a.output) :
    r≤a.output := by
  apply Nat.le_of_not_gt
  intro bad
  have lo : block (F.changed w) a.output≤block (F.changed w) r :=
    (F.changed w).label_mono (Nat.le_of_lt bad)
  have := h.early;have := h.old.large;have := own.order
  omega

theorem east_send (k : Tick p) (x : U.Index) (good : EchoTable.after F v q' k x) :
    EchoTable.after F w q k x := by
  refine EchoTable.extend_after h.phase ?_ k x good
  intro z kn late
  obtain ⟨z',yes,m,after⟩ := h.translate kn late
  exact ⟨z',yes,Nat.le_of_lt after,(h.offset (h.strict kn late) after m.output).symm,m.ahead⟩

theorem east : EchoTable.after F w q=EchoTable.after F v q' := by
  funext k x
  exact propext ⟨h.symm.east_send k x,h.east_send k x⟩

end Horizon
end
end GSH.Mixed.Cold

