module

public import GSH.Mixed.ResidueRow

@[expose] public section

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

open Journal Hot
variable {t t' x y : Incidence.Program α M V D₀ b Aux g.d}

variable {J : Dispatching F} {E : Ledger F} {A : AuditCap α M (Record D₀ M V b Aux) g.d}
    {u : Start p M V} {o : Ticket p M V} {d₀ : Bid p M V}

open Almanac
namespace Similar
variable (h : Similar J E A w v)
include h


theorem announcement (t : Incidence.Program α M V D₀ b Aux g.d) (i : Nat) :
    E.announce (attach w t) (point w t i)=E.announce (attach v t) (point v t i) :=
  h.get.2.2.2.1.atCut t i

theorem signal (t : Incidence.Program α M V D₀ b Aux g.d) (i : Nat) :
    E.signal w t i=E.signal v t i := by
  rw [Ledger.signal,Ledger.signal,h.announcement]

theorem closed (t : Incidence.Program α M V D₀ b Aux g.d) (i : Nat) :
    E.untilAt w t i=E.untilAt v t i := by
  by_cases l : (E.signal w t i).isSlot
  · have u := E.isGap l
    obtain ⟨u',k⟩ := E.settles (w:=w) u
    have edge := h.get.2.2.2.2.1.atCuts t (E.reached w t i)
    rw [Ledger.signal,ite_eq_left u] at l
    have m := ((iff_of_eq edge).mp ⟨l,k.symm⟩).2
    conv => rhs;rw [Ledger.untilAt,ite_eq_left u,m,local_point v u']
  rw [E.straight l, E.straight (w:=v) (i:=i)]
  rwa [←h.signal]

theorem notice (t : Incidence.Program α M V D₀ b Aux g.d) (i : Nat)
    (u : Start p M V) :
    E.notice w t (u.held (headAt w)) i=E.notice v t (u.held (headAt v)) i := by
  cases i with
  | zero => simp only [Ledger.notice,Start.held_same h.origin u]
  | succ i => rw [Ledger.notice,Ledger.notice,h.signal,h.closed]

theorem pass (s₀ : Replacement p) (t : Incidence.Program α M V D₀ b Aux g.d) (i : Nat) :
    E.permittedStart s₀ (headAt w) (attach w t) (headAt w) (point w t i) ↔
    E.permittedStart s₀ (headAt v) (attach v t) (headAt v) (point v t i) := by
  apply and_congr
  · unfold Ledger.archive
    rw [h.ok,h.announcement,archival.same h.origin]
    apply and_congr_right
    intro z
    have k := h.cumulative (h.ok.mpr z) (gap.valid t i)
    unfold point
    have ow : block (F.changed (attach w t)) (headAt w)≤
        block (F.changed (attach w t)) (headAt w+gap t i) :=
      Line.label_mono _ (Nat.le_add_right _ _)
    have ov : block (F.changed (attach v t)) (headAt v)≤
        block (F.changed (attach v t)) (headAt v+gap t i) :=
      Line.label_mono _ (Nat.le_add_right _ _)
    apply iff_of_eq
    congr 1
    omega
  apply not_congr
  constructor
  · rintro ⟨k,l,r,m⟩
    rw [point] at r
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
    have a := Nat.le_of_add_le_add_left r
    exact ⟨_,Nat.le_add_right (headAt v) d,Nat.add_le_add_left a _,
      (iff_of_eq (h.get.2.2.2.2.2.1 a (gap.valid t i))).mp m⟩
  rintro ⟨k,l,r,m⟩
  rw [point] at r
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  have a := Nat.le_of_add_le_add_left r
  exact ⟨_,Nat.le_add_right (headAt w) d,Nat.add_le_add_left a _,
    (iff_of_eq (h.get.2.2.2.2.2.1 a (gap.valid t i))).mpr m⟩

end Similar
end
end GSH.Mixed.Cold

