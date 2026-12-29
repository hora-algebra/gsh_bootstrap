module

public import GSH.Mixed.Geom.SmoothQualified

@[expose] public section

/-! Agreement of columns and all previously disclosed messages,
including the hypothetical completion of an open port. -/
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


namespace SmoothSite
variable (h : SmoothSite F r w v q)
include h

variable (prompt : F.SmoothPrompt J.S J.B) (voice : E.voice=F.voices U J.prompt)
include prompt voice

theorem fixed (after : r≤i) (a : Attend (F.changed w) i)
    (done : block (F.changed w) i<block (F.changed w) q) :
    E.voice.row (Journal.erase w) i=E.voice.row (Journal.erase v) i ∧
      E.voice.column (Journal.erase w) i=E.voice.column (Journal.erase v) i := by
  obtain ⟨e,f⟩ := h.issued prompt after a done
  rw [voice]
  simp only [Almanac.voices,Almanac.highRowAt,Almanac.highColumnAt,e,f,and_self]

end SmoothSite

open Almanac
namespace Ledger
variable (E : Ledger F) (h : SmoothSite F r w v q)
include h

theorem smooth_open (lt : i<q) (k : (E.announce w i).isSlot) :
    (E.announce v i).isSlot ∧ (E.announce w i).column=(E.announce v i).column := by
  obtain ⟨_,o⟩ := E.owns k
  obtain ⟨a,c,u,rfl,_⟩ := PortRef.Owned.spots o
  obtain ⟨d,u'⟩ := (h.opening u.start lt).holds
  rw [(E.low_at h.first u).1,(E.low_at h.second u').1]
  exact ⟨trivial,rfl⟩

theorem smooth_slots (lt : i<q) :
    (E.announce w i).isSlot ↔ (E.announce v i).isSlot :=
  ⟨fun k => (E.smooth_open h lt k).1,fun k => (E.smooth_open h.symm lt k).1⟩

variable (prompt : F.SmoothPrompt J.S J.B) (voice : E.voice=F.voices U J.prompt)
include prompt voice

theorem smooth_high (after : r≤i) (k : ¬(E.announce w i).isSlot)
    (old : block (F.changed w) i<block (F.changed w) q) :
    E.announce w i=E.announce v i := by
  have l := CommonSite.is_after (F:=F) (w:=w) old
  by_cases a : Attend (F.changed w) i
  · obtain ⟨m,n⟩ := h.fixed prompt voice after a old
    rw [E.high_at h.first a,E.high_at h.second ((h.same_visit (Nat.le_of_lt l)).mp a),m,n]
  · rw [E.quiet k a,E.quiet ((not_congr (E.smooth_slots h l)).mp k)
      ((not_congr (h.same_visit (Nat.le_of_lt l))).mp a)]

theorem smooth_column (after : r≤i) (before : i<q)
    (shown : (E.announce w i).isSlot ∨ block (F.changed w) i<block (F.changed w) q) :
    (E.announce w i).present=(E.announce v i).present ∧
      (E.announce w i).column=(E.announce v i).column := by
  by_cases k : (E.announce w i).isSlot
  · obtain ⟨t,l⟩ := E.smooth_open h before k
    exact ⟨propext ⟨fun _ => E.nonempty t,fun _ => E.nonempty k⟩,l⟩
  rw [E.smooth_high h prompt voice after k (shown.resolve_left k)]
  exact ⟨rfl,rfl⟩

theorem smooth_message (tuned : Tuned E) (after : r≤i)
    (old : block (F.changed w) i+E.times.delay≤block (F.changed w) q) :
    E.announce w i=E.announce v i ∧ E.closeAt w i=E.closeAt v i ∧ E.closeAt w i<q := by
  have := E.first
  have := E.wait
  have early := CommonSite.is_after (F:=F) (w:=w) (i:=i) (q:=q) (by omega)
  by_cases k : (E.announce w i).isSlot
  · obtain ⟨_,o⟩ := E.owns k
    obtain ⟨a,c,u,rfl,_⟩ := PortRef.Owned.spots o
    have m := h.owns u after (by omega)
    obtain ⟨l,j⟩ := E.low_at h.first u
    obtain ⟨l',j'⟩ := E.low_at h.second m
    rw [l,l',j,j',propext (h.qualified (m:=E.radius) tuned after (by omega) (by omega))]
    exact ⟨rfl,rfl,h.resolved u after (by omega)⟩
  rw [E.plain k,E.plain ((not_congr (E.smooth_slots h early)).mp k)]
  exact ⟨E.smooth_high h prompt voice after k (by omega),rfl,early⟩


end Ledger
end
end GSH.Mixed.Cold
