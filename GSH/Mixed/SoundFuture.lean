module

public import GSH.Mixed.SoundCurrent

@[expose] public section

/-! A future challenge through the hit needs a low column at
an opening, or a completed high call. In the single exceptional
orbit block the latter is exempt by definition. -/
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

variable {o : Ticket p M V} {d₁ : Bid p M V} {e : EarlierOrder p M V}
    {θ : StoredOrder p M V} {role : Control.Role} {origin close anchor hit : Nat}
    {B₁ : Booklet p β D V}


namespace Hearing
variable (dₓ : Hearing J E w u r role i j k hit o) (h : SmoothSite F r w v q) (end₀ : hit≤q)
include dₓ h end₀

theorem revealed (op : Operative J E)
    (later : Notice.first role j l) (before : l<hit)
    (exc : ¬Notice.excused o.plan.aim.general (block (F.changed v) hit)
      (block (F.changed v) l) (E.announce v l)) :
    (E.announce w l).present=(E.announce v l).present ∧
    (E.announce w l).column=(E.announce v l).column := by
  have lq := Nat.lt_of_lt_of_le before end₀
  have e : j≤l := later.elim Nat.le_of_lt (fun g => Nat.le_of_eq g.1)
  apply E.smooth_column h op.prompt op.voice
    (Nat.le_trans dₓ.past (Nat.le_trans dₓ.span e)) lq
  by_cases yes : (E.announce w l).isSlot
  · exact .inl yes
  apply Or.inr
  apply Nat.lt_of_lt_of_le _ ((F.changed w).label_mono end₀ : block (F.changed w) hit≤_)
  cases t : o.plan.aim.general with
  | false => exact Archive.before_visit (dₓ.target.ordinary dₓ.seat t) before
  | true =>
    apply Nat.lt_of_le_of_ne ((F.changed w).label_mono (Nat.le_of_lt before))
    intro eq
    apply exc
    exact ⟨mt (E.smooth_slots h lq).mpr yes,t,by
      rw [←h.same_block end₀,←h.same_block (Nat.le_of_lt lq)];exact eq.symm⟩

theorem challenged (op : Operative J E) :
    Notice.forward E v (Notice.sender E v u role i) role j hit o.plan.aim.general := by
  intro x after before seen close exc
  have b := Nat.lt_of_lt_of_le before end₀
  have f := Nat.le_trans (Nat.le_of_lt dₓ.timely) end₀
  obtain ⟨p₁,p₂⟩ := dₓ.revealed h end₀ op after before exc
  rw [←dₓ.announced h end₀ op,←h.same_block (Nat.le_of_lt b),←h.same_block f,←p₂]
  apply dₓ.prediction x after before (p₁ ▸ seen)
  · rwa [propext (E.smooth_slots h b),h.same_block (Nat.le_of_lt b),h.same_block f]
  unfold Notice.excused at *
  rwa [propext (E.smooth_slots h b),h.same_block (Nat.le_of_lt b),h.same_block end₀]

end Hearing

end
end GSH.Mixed.Cold
