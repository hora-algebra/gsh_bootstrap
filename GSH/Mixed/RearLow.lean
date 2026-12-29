module

public import GSH.Mixed.RearEast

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



namespace Rear
variable (h : Rear E w v l l' r r' q q')
include h


theorem low (size : b≤L) (cal : Calibrated E) (start : q≤a.output)
    (old : a.Own c L (erase w)) (new : a'.Own c' L (erase v))
    (e : a.Shift a' r r') (f : c.Shift c' r r')
    (pass : E.pilot.Qualified E.radius w a.output) :
    E.pilot.Qualified E.radius v a'.output := by
  rw [E.pilot.actual _ h.ok old] at pass
  rw [E.pilot.actual _ h.valid new]
  obtain ⟨p₀,prev,next,last⟩ := pass
  have pos := Nat.le_trans start old.owned.order.1
  have late := Nat.le_trans h.early pos
  refine ⟨?_,h.previous start e f old new prev,h.following pos e f old new next,?_⟩
  · obtain ⟨B,Z,k,near,both⟩ := cal
    rw [both] at p₀ ⊢
    obtain ⟨a₀,c₀⟩ := (F.reports (B:=B) Z k old).mp p₀
    exact (F.reports (B:=B) Z k new).mpr
      ⟨h.opens start e near a₀,h.closes size old.end_known late f c₀⟩
  have lim := old.owned.order.2
  rw [erase_head] at lim
  have := h.offset late (Nat.le_trans late lim) f.output h.size
  omega

theorem paired (size : b≤L) (cal : Calibrated E) (start : q≤a.output)
    (old : a.Own c L (erase w)) (new : a'.Own c' L (erase v))
    (e : a.Shift a' r r') (f : c.Shift c' r r') :

    SignalAt U ((q':Int)-q) (E.announce w a.output) (E.announce v a'.output) ∧
      E.closeAt w a.output+q'=E.closeAt v a'.output+q := by
  have := h.shift
  have y : q'≤a'.output := by have := e.output;omega
  rw [(E.low_at h.ok old).1,(E.low_at h.valid new).1,
    (E.low_at h.ok old).2,(E.low_at h.valid new).2,show (q':Int)-q=(r':Int)-r by omega]
  exact ⟨⟨⟨Iff.rfl,Iff.rfl,rfl,⟨h.low size cal start old new e f,
    h.symm.low size cal y new old e.symm f.symm⟩,fun _ => f.normalized.row⟩,
    fun _ => e.normalized.column⟩,by have := f.output;omega⟩

theorem slot (pos : q≤i) (eq : i+r'=i'+r)
    (a₀ : (E.announce w i).isSlot) :
    ∃ (a c a' c' : PortRef α M V D₀ b Aux g.d),
      a.Own c L (erase w) ∧ a'.Own c' L (erase v) ∧
      a.Shift a' r r' ∧ c.Shift c' r r' ∧ i=a.output ∧ i'=a'.output := by
  obtain ⟨_,_,z⟩ := E.slot.mp a₀
  obtain ⟨a,c,d,rfl,_⟩ := PortRef.Owned.spots z
  obtain ⟨a',c',k,e,f⟩ := h.own d (Nat.le_trans h.early (Nat.le_trans pos d.owned.order.1))
  exact ⟨_,_,_,_,d,k,e,f,rfl,by have := e.output;omega⟩


end Rear
end
end GSH.Mixed.Cold
