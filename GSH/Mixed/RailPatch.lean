module

public import GSH.Mixed.CommonRewrite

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

variable {z₁ : Journal α M (Record D₀ M V b Aux) g.d}

theorem Stamps.append_right (w : Journal α M (Record D₀ M V b Aux) g.d)
    (same : erase z₁=t) : Stamps (headAt w) (attach w t) (w++z₁) := by
  refine ⟨by simp only [attach,erase_add,same,returns],?_⟩
  intro i lo
  exact (full t).trans (past lo).symm

theorem Rear.patch
    (h : Rear E (attach w t) (attach v t) l l' r r' (headAt w) (headAt v))
    (same : erase z₁=t) (lo : headAt w≤q) (e : q+r'=q'+r)
    (present : Attend (F.changed (w++z₁)) q) :
    Rear E (w++z₁) (v++z₁) l l' r r' q q' := by
  have u := Stamps.append_right w same
  have z := Stamps.append_right v same
  have a := u.observed h.visit.1
  have b₀ := z.observed h.symm.visit.1
  have start := h.early
  have eq := h.shift
  refine ⟨⟨?_,h.aligned,?_,?_,(attended_same a start).mp h.prior,
    (attended_same b₀ h.symm.early).mp h.other,?_⟩,e,by omega,?_,?_,present⟩
  · rw [←u.same,←z.same];exact h.suffix
  · rw [←u.same];exact h.first
  · rw [←z.same];exact h.second

  · intro i pos
    by_cases early : r+i≤headAt w
    · rw [←u.old _ early,←z.old _ (by omega)]
      exact h.payments i pos
    rw [future (by omega),future (by omega : headAt v<r'+i)]
    rw [show r+i-headAt w=r'+i-headAt v by omega]
  · apply Nat.le_trans _ (show block (F.changed (w++z₁)) (headAt w)≤_ from
      (F.changed (w++z₁)).label_mono lo)
    unfold block
    rw [←a.label (a.pick 0) start,←a.label (a.pick 0) (Nat.le_refl _)]
    exact h.warm
  apply Nat.le_trans _ ((F.changed (w++z₁)).ordered s.δ lo)
  rw [←u.cost,←u.cost]
  exact h.deep

end
end GSH.Mixed.Cold

