module

public import GSH.Mixed.WatchCurrent

@[expose] public section

/-! The forecast cutoff deliberately avoids the unknown final high column. -/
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

variable {Θ η cut₀ key key₁ x₀ y₀ i₀ rank length₀ : Nat}

namespace Watch
variable (dₓ : Watch J E w u r q role i j k cut₀ o) (h : SmoothSite F r w v q)
include dₓ h

theorem smooth (op : Operative J E) : Watch J E v u r q role i j k cut₀ o := by
  have early := Nat.le_trans dₓ.early dₓ.anchor
  have time := dₓ.waited
  have := E.first
  have := E.wait
  have heard : Notice.sender E w u role i=Notice.sender E v u role i := by
    unfold Notice.sender;rw [(dₓ.opening h op).1]
  refine ⟨h.second,dₓ.past,dₓ.proposal h op,heard ▸ dₓ.source,dₓ.early,dₓ.anchor,
    dₓ.span,by rw [←h.same_block (Nat.le_refl _)]; exact dₓ.remembered,
    by rw [←h.same_block early,←h.same_block (Nat.le_refl _)]; exact time,
    ?_,dₓ.omitted h op,?_⟩
  · intro slot
    exact h.qualifies op.tuned dₓ.past (by omega) (by omega) (dₓ.passed slot)
  intro m after before seen close
  have a : j≤m := after.elim Nat.le_of_lt (fun g => Nat.le_of_eq g.1)
  have b := Nat.le_trans dₓ.past (Nat.le_trans dₓ.span a)
  have late := dₓ.remembered
  rw [h.same_block (Nat.le_refl _)] at late
  have lt : m<q := SmoothSite.is_after (F:=F) (w:=v) (by omega)
  have lm := Nat.le_of_lt lt
  have lj := Nat.le_trans a lm
  rw [←h.same_block lm] at before
  obtain ⟨s₀,s₁⟩ := E.smooth_column h op.prompt op.voice b lt (.inr
    (Nat.lt_of_lt_of_le before dₓ.remembered))
  rw [←h.same_block lm,←h.same_block lj,←s₁,←heard]
  apply dₓ.prediction m after before (s₀ ▸ seen)
  rwa [propext (E.smooth_slots h lt),h.same_block lm,h.same_block lj]

end Watch
end
end GSH.Mixed.Cold
