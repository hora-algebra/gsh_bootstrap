module

public import GSH.Mixed.QueuePrefix
public import GSH.Mixed.Geom.SmoothVoices
public import GSH.Mixed.Geom.SmoothSpot

@[expose] public section

/-! Unabbreviated owners of already resolved records are unchanged
by a smooth alteration of the next active interval. -/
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

theorem beyond (k : a.Mate c L (Journal.erase w)) (after : r≤a.output)
    (old : block (F.changed w) a.output + 22 ≤ block (F.changed w) q) :
    c.output<q := by
  apply Nat.lt_of_not_ge
  intro bad
  have := k.2.1.early_site (F:=F) h.first h.here.2 bad
  have := k.positions
  have := F.space.facts
  have := F.space.large
  have := h.pending.short F h.first after (show q≤a.output+101*s.δ by omega)
  omega

omit h in
theorem is_after (old : block (F.changed w) i < block (F.changed w) q) : i<q :=
  Nat.lt_of_not_ge (fun le => Nat.not_le_of_lt old ((F.changed w).label_mono le))

theorem opening (u : a.Open L (Journal.erase w)) (early : a.output<q) :
    a.Open L (Journal.erase v) := by
  have pos := F.space.facts
  refine ⟨u.1.from_smooth h.same early,?_⟩
  rintro ⟨z,k⟩
  exact u.2 ⟨z,k.1.from_smooth h.same.symm (Nat.lt_trans (k.order (by omega)) early),
    u.1,k.2.2⟩

theorem mate (k : a.Mate c L (Journal.erase w)) (after : r≤a.output)
    (old : block (F.changed w) a.output + 22 ≤ block (F.changed w) q) :
    a.Mate c L (Journal.erase v) :=
  ⟨k.1.from_smooth h.same (is_after (w:=w) (F:=F) (by omega)),
    k.2.1.from_smooth h.same (h.beyond k after old),k.2.2⟩

theorem owns (k : a.Own c L (Journal.erase w)) (after : r≤a.output)
    (old : block (F.changed w) a.output + 22 ≤ block (F.changed w) q) :
    a.Own c L (Journal.erase v) := by
  rcases k with ⟨l,rfl⟩|m
  · have early := is_after (w:=w) (F:=F) (q:=q) (i:=a.output) (by omega)
    refine Or.inl ⟨⟨h.opening l.1 early,?_⟩,rfl⟩
    rintro ⟨z,e⟩
    rw [h.same_block (Nat.le_of_lt early),h.same_block (Nat.le_refl _)] at old
    exact l.2 ⟨z,h.symm.mate e after old⟩
  exact Or.inr (h.mate m after old)

theorem resolved (k : a.Own c L (Journal.erase w)) (after : r≤a.output)
    (old : block (F.changed w) a.output + 22 ≤ block (F.changed w) q) :
    c.output<q := by
  rcases k with ⟨_,rfl⟩|m
  · exact is_after (w:=w) (F:=F) (by omega)
  exact h.beyond m after old

theorem past_weak (early : a.output<q) (k : F.Previous m w a c) : F.Previous m v a c := by
  intro z z0 before le
  have b := Nat.lt_trans before early
  apply k z (z0.from_smooth h.same.symm b) before
  rw [h.same_block (Nat.le_of_lt early),h.same_block (Nat.le_of_lt b)]
  exact le



end SmoothSite
end
end GSH.Mixed.Cold

