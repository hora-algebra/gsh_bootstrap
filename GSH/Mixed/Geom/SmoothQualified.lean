module

public import GSH.Mixed.Geom.SmoothReservations

@[expose] public section

/-! The fixed lag is sufficient for the actual low qualification
test, even at an observed site that is not visited. -/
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

theorem finished {h : Nat} (e : SmoothSite F r w v q) (k : F.EndOK (B:=lamp) Z h w c)
    (enough : block (F.changed w) c.output+(10+h)<block (F.changed w) q) :
    F.EndOK (B:=lamp) Z h v c := by
  refine ⟨e.second,?_⟩
  have g := k.2
  cases t : c.east with
  | some j =>
    rw [t] at g
    exact e.forecast g (by omega)
  | none =>
    rw [t] at g
    obtain ⟨z,l,m,u⟩ := g
    exact ⟨z,l,e.morning m (by omega),e.forecast u (by omega)⟩


theorem send_reports (h : Nat) (e : SmoothSite F r w v q)
    (k : a.Own c L (Journal.erase w)) (start : r≤a.output)
    (time : block (F.changed w) a.output+(33+h)≤block (F.changed w) q)
    (yes : F.AnnouncedAt (B:=lamp) Z h w a.output) : F.AnnouncedAt (B:=lamp) Z h v a.output := by
  have end0 := k.span F e.first e.pending start
  have y := SmoothSite.is_after (w:=w) (F:=F) (i:=a.output) (q:=q) (by omega)
  obtain ⟨t,m⟩ := (F.reports (B:=lamp) Z h k).mp yes
  exact (F.reports (B:=lamp) Z h (e.owns k start (by omega))).mpr
    ⟨e.opened t (Nat.le_of_lt y),e.finished m (by omega)⟩


variable (h : SmoothSite F r w v q)
include h

theorem stable (tuned : Tuned E)
    (k : a.Own c L (erase w)) (start : r≤a.output)
    (time : block (F.changed w) a.output+E.pilot.lag≤block (F.changed w) q)
    (yes : E.pilot.eligible w a.output) : E.pilot.eligible v a.output := by
  obtain ⟨B,Z,h₀⟩ := tuned
  rw [h₀] at time yes ⊢
  exact send_reports (Z:=Z) (lamp:=B) E.times.near h k start time yes

theorem next_weak (early : c.output<q)
    (room : block (F.changed w) c.output+m<block (F.changed w) q)
    (k : F.Following m w a c) : F.Following m v a c := by
  intro z z0 after le
  rw [h.same_block (Nat.le_of_lt early),h.same_block (Nat.le_refl _)] at room
  have b := is_after (w:=v) (F:=F) (i:=z.output) (q:=q) (by omega)
  apply k z (z0.from_smooth h.same.symm b) after
  rw [h.same_block (Nat.le_of_lt early),h.same_block (Nat.le_of_lt b)]
  exact le

variable (tuned : Tuned E)
include tuned

theorem active (u : a.Own c L (Journal.erase w)) (after : r≤a.output)
    (time : block (F.changed w) a.output+(23+2*m)≤block (F.changed w) q)
    (lag : block (F.changed w) a.output+E.pilot.lag≤block (F.changed w) q)
    (yes : E.pilot.TrueAt m w a c) : E.pilot.TrueAt m v a c := by
  have b := h.resolved u after (by omega)
  have a0 := Nat.lt_of_le_of_lt u.order b
  have before := u.span F h.first h.pending after
  refine ⟨h.stable tuned u after lag yes.1,h.past_weak a0 yes.2.1,
    h.next_weak b (by omega) yes.2.2.1,?_⟩
  have last : q≤headAt v := by
    rw [←Journal.erase_head]
    exact h.same.lengths.2
  have ended : block (F.changed v) q≤block (F.changed v) (headAt v) :=
    (F.changed v).label_mono last
  rw [h.same_block (Nat.le_of_lt b)] at before
  rw [h.same_block (Nat.le_refl _)] at time
  omega

theorem qualifies (after : r≤i)
    (time : block (F.changed w) i+(23+2*m)≤block (F.changed w) q)
    (lag : block (F.changed w) i+E.pilot.lag≤block (F.changed w) q)
    (yes : E.pilot.Qualified m w i) : E.pilot.Qualified m v i := by
  obtain ⟨_,k,_⟩ := yes.2.2
  obtain ⟨a,c,u,rfl,_⟩ := PortRef.Owned.spots k
  have k' := h.owns u after (by omega)
  exact (E.pilot.actual m h.second k').mpr (h.active tuned u after time lag ((E.pilot.actual m h.first u).mp yes))

theorem qualified (after : r≤i)
    (time : block (F.changed w) i+(23+2*m)≤block (F.changed w) q)
    (lag : block (F.changed w) i+E.pilot.lag≤block (F.changed w) q) :
    E.pilot.Qualified m w i ↔ E.pilot.Qualified m v i := by
  refine ⟨h.qualifies tuned after time lag,?_⟩
  have e := is_after (w:=w) (F:=F) (q:=q) (i:=i) (by omega)
  rw [h.same_block (Nat.le_of_lt e),h.same_block (Nat.le_refl _)] at time lag
  exact h.symm.qualifies tuned after time lag



end SmoothSite
end
end GSH.Mixed.Cold

