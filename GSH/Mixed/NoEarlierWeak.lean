module

public import GSH.Mixed.SameLaunch

@[expose] public section

/-!
At a clean checkpoint there is no earlier pending weak challenge
to any subsequent fresh visit. An earlier paired slot is checked
by its own opening time and its own possibly later finish time.
-/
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

namespace Dossier

variable {a c z : PortRef α M V D₀ b Aux g.d}
    {o : Ticket p M V} {d₁ : Bid p M V}


namespace Passage
variable (h : Passage F S x S₁ t)
include h


theorem free (clean : Clear E S (x++t) (block (F.changed (S.script (x++t))) S₁.first))
    (J : Dispatching F) (i : Nat) (j : Nat) (earlier : j≤x.length)
    (z : ((S.sample J E (x++t)).notice j).present) :
    ¬(S.sample J E (x++t)).WeakRefusal E.times (x.length+(i+1)) j := by
  let B := S.sample J E (x++t)
  rintro ⟨⟨_,slot,_,le⟩,pass⟩
  have e := B.slot.mp slot
  cases j with
  | zero => exact B.installed e
  | succ j =>
    have prior : S.position (x++t) j<S₁.first := by
      rw [←h.atCut]
      exact point_strict _ ((FirstGap.split x t).mpr h.cut) earlier
    have here := h.pair.start.resolve_left (by omega)

    have gap := Archive.heard z
    rw [Archive.query gap] at e pass
    have low : (E.announce (S.script (x++t)) (S.position (x++t) j)).isSlot := e
    obtain ⟨_,_,active⟩ := E.slot.mp low
    obtain ⟨a,c,k,u,_⟩ := PortRef.Owned.spots active
    have main := E.low_at h.ok k
    rw [←u,main.1] at pass
    have through : S.position (x++t) (E.untilAt S.past (x++t) j)=c.output := by
      have m := main.2
      rw [u] at m
      exact (E.settles (w:=S.past) gap).2.trans m
    change B.clock (x.length+(i+1)) ≤
      B.clock (E.untilAt S.past (x++t) j+1)+_ at le
    rw [←Nat.add_assoc,Archive.time h.ok,Archive.time h.ok,h.pos,through] at le
    rw [←u] at prior
    have hi : block (F.changed (S.script (x++t))) S₁.first≤
        block (F.changed (S.script (x++t))) c.output+E.times.near :=
      Nat.le_trans ((F.changed _).label_mono (bounds S₁.past t i).1) le
    exact clean _ ⟨a,c,k,by rw [u];exact (bounds _ _ _).1,pass,
      Archive.before_visit here.1 prior,hi,rfl⟩

end Passage

end Dossier
end
end GSH.Mixed.Cold

