module

public import GSH.Mixed.NoOlder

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

namespace Dossier

variable {a c z : PortRef α M V D₀ b Aux g.d}
    {o : Ticket p M V} {d₁ : Bid p M V}

variable {l l' r' q' i' j' : Nat}

variable {age : Age p} {letter : RightPacket p M V} {price : M → V}
    {packet item : Pay.Packet (Content p M V)} {entry : Cached p M V}
    {goal : Pay.Goal}


structure CloseAt (F : Almanac T R s C L (Record D₀ M V b Aux))
    (v w : Journal α M (Record D₀ M V b Aux) g.d) (r q : Nat) : Prop where
  same : erase v=erase w
  left : Almanac.permitted L v
  low : r≤q
  live : Attend (F.changed v) q
  arrive : Attend (F.changed v) r
  seen : ∀ i, r≤i → i≤q → (Attend (F.changed v) i ↔ Attend (F.changed w) i)
  balance : ∀ i, r≤i → i≤q → block (F.changed v) i+block (F.changed w) q=
    block (F.changed w) i+block (F.changed v) q

theorem Phase.current
    (h : Phase J E v S w t) (paid : Attend (F.changed v) S.first)
    (post : F.readPost (erase v) r=some entry)
    (low : r≤S.first) (past : ∀ i, r<i → i≤S.first → ¬Paid v i) :
    CloseAt F v (S.script t) r S.first := by
  have k : Coupled F r (S.script t) (attach w t) := by
    refine ⟨h.held.same,.inr ⟨occupied (h.word ▸ post),occupied (h.later.text ▸ post)⟩,?_⟩
    intro i later
    rw [attach,full]
    refine iff_of_false (h.untagged_from past _ later) ?_
    intro b
    have y := b.bounds.2
    exact past _ later (h.held.length ▸ y) ((h.later.marked_before y).mpr b)

  have live := (h.live.mp paid.alive).1
  have e := h.later.uncovered h.held Quiet.initial (Nat.le_add_right _ _) live
  have ready := h.reached.valid
  refine ⟨h.word,by rw [Almanac.permitted,h.word];exact ready,low,paid,occupied post,?_,?_⟩
  · intro i a z
    exact (attended_same e z).symm.trans (k.attend a).symm
  intro i a z
  have y := k.offset a low
  unfold block at *
  unfold first at y ⊢
  rw [e.label (e.pick 0) z,e.label (e.pick 0) (Nat.le_refl _)] at y
  omega

namespace CloseAt
variable (h : CloseAt F v w r q)
include h

theorem mirror : CloseAt F w v r q :=
  ⟨h.same.symm,by rw [Almanac.permitted,←h.same];exact h.left,h.low,(h.seen _ h.low (Nat.le_refl _)).mp h.live,
    (h.seen _ (Nat.le_refl _) h.low).mp h.arrive,fun i a b => (h.seen i a b).symm,
    fun i a b => (h.balance i a b).symm⟩

theorem elapsed_eq (u : r≤i) (z : i≤q) :
    elapsed (F.changed v) i q=elapsed (F.changed w) i q := by
  have a := h.balance i u z
  rw [elapsed,ite_eq_left h.live,elapsed,ite_eq_left h.mirror.live];omega

theorem stage (u : r≤i) (z : i≤q) :
    AtAge (F.changed v) i q m ↔ AtAge (F.changed w) i q m := by
  rw [AtAge,AtAge,propext (h.seen i u z),h.elapsed_eq u z]

end CloseAt

end Dossier
end
end GSH.Mixed.Cold

