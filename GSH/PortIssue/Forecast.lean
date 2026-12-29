module

public import GSH.PortIssue.OnTime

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
namespace Dossier
variable {S S₁ : RegisterState A M V D b Aux g.d}


structure LaterChecks (E : Ledger F) (w : Journal A M (Record D M V b Aux) g.d)
    (c : PortRef A M V D b Aux g.d) (r : Nat) (z₀ : Mandate p M V) : Prop where
  low : ∀ z : PortRef A M V D b Aux g.d, z.Open L (erase w) →
    c.output<z.output → z.output≤r → Beacon.Signed U c.row z.column
  high : z₀.mode≠Pay.Mode.terminalV →
    ∀ i, Attend (F.changed w) i → c.output<i → i<r →
    block (F.changed w) c.output+E.times.near<block (F.changed w) i →
    ¬(z₀.aim.general ∧ block (F.changed w) r=block (F.changed w) i) →
    Beacon.Signed U c.row (E.voice.column (erase w) i)

namespace Approved
variable (h : Approved J E S t a c i j k o d)
include h

theorem low_sign
    (later : LaterChecks E (S.script t) c (S.position t j) d.plan)
    (gap : FirstGap t l)
    (high : c.output<S.position t l)
    (low : l<j)
    (slot : (E.announce (S.script t) (S.position t l)).isSlot) :
    (S.sample J E t).sign U (i+1) (l+1) := by
  obtain ⟨_,_,z0⟩ := E.slot.mp slot
  obtain ⟨z,z',own,point,_⟩ := PortRef.Owned.spots z0
  rw [Booklet.sign,h.toPortIssue.notice,Archive.query gap,←point,(E.low_at h.toPortIssue.valid own).1]
  apply (c.norm_ok.signs z.norm_ok).mp
  apply later.low z own.start
  · rwa [point]
  rw [point];exact point_order _ _ (Nat.le_of_lt low)

theorem high_range (typed : Archive.Typed E) (gap : FirstGap t l)
    (off : ¬(E.announce (S.script t) (S.position t l)).isSlot)
    (visible : ¬(S.sample J E t).Hidden E.times (i+1) (l+1))
    (test : ¬(S.sample J E t).exempt (i+1) (l+1)) :
    d.plan.mode≠Pay.Mode.terminalV ∧
    block (F.changed (S.script t)) c.output+E.times.near<
      block (F.changed (S.script t)) (S.position t l) ∧
    ¬(d.plan.aim.general ∧ block (F.changed (S.script t)) (S.position t j)=
      block (F.changed (S.script t)) (S.position t l)) := by
  have visit : (S.sample J E t).kind (l+1)=.visit := by
    apply (Booklet.visit _).mpr
    rw [Archive.query gap]
    exact ⟨Nat.succ_ne_zero _,off⟩
  rw [Booklet.Hidden,h.toPortIssue.close_clock,Archive.time h.toPortIssue.valid] at visible
  rw [Booklet.exempt,h.request typed] at test
  change ¬(_ ∧ (decide (d.plan.mode=Pay.Mode.terminalV)=true ∨
    d.plan.aim.general ∧ (S.sample J E t).clock (j+1)=(S.sample J E t).clock (l+1))) at test
  rw [Archive.time h.toPortIssue.valid,Archive.time h.toPortIssue.valid] at test
  exact ⟨fun u => test ⟨visit,.inl (decide_eq_true u)⟩,
    Nat.lt_of_not_ge fun e => visible ⟨.inr ⟨h.toPortIssue.kind,visit⟩,e⟩,
    fun e => test ⟨visit,.inr e⟩⟩

theorem high_sign (typed : Archive.Typed E)
    (later : LaterChecks E (S.script t) c (S.position t j) d.plan)
    (gap : FirstGap t l)
    (high : c.output<S.position t l) (low : l<j)
    (off : ¬(E.announce (S.script t) (S.position t l)).isSlot)
    (on : ((S.sample J E t).notice (l+1)).present)
    (visible : ¬(S.sample J E t).Hidden E.times (i+1) (l+1))
    (test : ¬(S.sample J E t).exempt (i+1) (l+1)) :
    (S.sample J E t).sign U (i+1) (l+1) := by
  obtain ⟨ord,far,u⟩ := h.high_range typed gap off visible test
  rw [Archive.query gap] at on
  have v := ((E.visit off).mp on).2
  have bound : S.position t l<S.position t j := point_strict _ (h.reach.ord (h.plan ▸ ord)).1 low
  rw [Booklet.sign,h.toPortIssue.notice,Archive.query gap,E.high_at h.toPortIssue.valid v]
  have col : ColumnsAt U 0 (E.voice.column (erase (S.script t)) (S.position t l))
      (E.voice.column (erase (S.script t)) (S.position t l)) := rfl
  exact (same_signed c.norm_ok.row col).mp (later.high ord _ v high bound far u)
end Approved

end Dossier
end
end GSH.Mixed.Cold

