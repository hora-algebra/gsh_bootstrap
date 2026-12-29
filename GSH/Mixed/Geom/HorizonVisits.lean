module

public import GSH.Mixed.Geom.HorizonSlots

@[expose] public section

/-! Every prior visit used by a far open port is strictly past
the two records under comparison. Its undisturbed arrival can
be read directly from the unspent path. -/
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
private theorem regular (here : Attend (F.changed w) q) (pending : Pending w q)
    (past : q<i) (a : Attend (F.changed w) i) : F.RegularArrival w i := by
  refine ⟨a,.inr ?_⟩
  obtain ⟨_,m,rfl⟩ := Orbit.suffix here a (Nat.le_of_lt past)
  cases m with
  | zero => exact False.elim ((Nat.lt_irrefl _) past)
  | succ m =>
    have lt := (F.changed w).chart.strict_time (Nat.lt_succ_self m) q
    have low : q≤(F.changed w).chart.step q m :=
      (F.changed w).chart.order_time (Nat.zero_le _) _
    refine ⟨_,lt,Orbit.add here ⟨Nat.lt_trans lt a.1,m,rfl⟩,?_⟩
    rw [←(pending.after _).successor low]
    rfl

theorem transport (past : block (F.changed w) q<block (F.changed w) i)
    (hit : Attend (F.changed w) i) :
    ∃ i', i+j'=i'+j ∧ q'<i' ∧ Attend (F.changed v) i' := by
  have move : (F.changed w).next q≤i := by
    apply Nat.le_of_not_gt
    intro bad
    have lt := Archive.before_visit h.roads.left bad
    have up : block (F.changed w) ((F.changed w).next q)=block (F.changed w) q+1 := by
      obtain ⟨y,m,k⟩ := h.old.here
      have e : (F.changed w).chart.step ((F.changed w).pick 0) (m+1)=(F.changed w).next q := by
        rw [Chart.step_succ,k];rfl
      unfold block
      rw [Line.visit _ e h.roads.left.1,Line.visit _ k y]
    omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le move
  have gt : q'<(F.changed v).next q' :=
    (F.changed v).chart.strict_time (show 0<1 by omega) _
  exact ⟨(F.changed v).next q'+k,by have := h.root;omega,by omega,
    h.roads.move move (by omega) hit⟩

variable {x x' : Nat}

theorem claim (pos : q'<i') (e : i+j'=i'+j)
    (far : block (F.changed w) q + E.times.near<block (F.changed w) i)
    (p₀ : F.Prior E.times.near w i x) :
    ∃ x', x+j'=x'+j ∧ F.Prior E.times.near v i' x' := by
  obtain ⟨lt,hit,near⟩ := p₀
  have late : block (F.changed w) q<block (F.changed w) x := by omega
  have early := CommonSite.is_after (F:=F) (w:=w) late
  obtain ⟨x',eq,after,yes⟩ := h.transport late hit
  have := h.offset early after eq
  have := h.offset (Nat.lt_trans early lt) pos e
  exact ⟨x',eq,by omega,yes,by omega⟩

theorem previous_visit (pos : q'<i') (e : i+j'=i'+j)
    (far : block (F.changed w) q + E.times.near<block (F.changed w) i)
    (p₀ : F.Prev w i x) :
    ∃ x', x+j'=x'+j ∧ F.Prev v i' x' := by
  obtain ⟨lt,hit,near⟩ := p₀
  have late : block (F.changed w) q<block (F.changed w) x := by omega
  have early := CommonSite.is_after (F:=F) (w:=w) late
  obtain ⟨x',eq,after,yes⟩ := h.transport late hit.1
  have := h.offset early after eq
  have := h.offset (Nat.lt_trans early lt) pos e
  exact ⟨x',eq,by omega,regular h.new.here h.newPending after yes,by omega⟩

end Horizon
end
end GSH.Mixed.Cold

