module

public import GSH.Mixed.VAging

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

variable {l left right t₀ x₀ y₀ u₀ : Incidence.Program α M V D₀ b Aux g.d}
    {name : VName p} {π : LowPlan p M V}
    {z₀' z₁ z₂ : V} {age : Age p} {letter : RightPacket p M V}
    {price : M → V} {slot₀ slot₁ i₀ j₀ q₀ q₁ k₀ h : Nat}
    {post : Option Nat} {action : HAction p M V}
    {read : ((J.press E A phi).agenda.queries L).Reader}

variable {v' w' : Journal α M (Record D₀ M V b Aux) g.d}
    {cap j' l' m' r' q' a₀ l₀ : Nat}
variable {slot : Nat} {explicit : Explicit p M V} {Δ : Int} {goal : Pay.Goal}
    {recent : Recent p} {m₀ m₁ : Message p} {«recall» : PacketSpec.Recall p M V}
    {row : Row p} {src : Beacon.Past p} {f : Residual p M V}
    {packet : Pay.Packet (Content p M V)}
    {key key' dest key₀ N : Nat}

variable {e : Nat}

variable {place : Position p} {r₁ : Nat}


theorem VSlot.collect (old : VSlot J E v q S w x a₀) (op : Operating J E)
    (pay : S.Due J E (x++rest v q) key (x.length+h) d₀)
    (le : key≤x.length) :
    ∃ slot o e, Bill J E S x (rest v q) key h d₀ slot o e := by
  let t := x++rest v q
  let P := F.changed (S.script t)
  obtain ⟨slot,o,draw,moves,paid⟩ := pay.1.applied
  have early := old.rank pay le draw
  have before := show S.position t slot≤S.position t x.length from point_order _ _ early
  have ends : Attend P (S.position t x.length) := by
    rw [old.stamp]
    exact old.present old.visit
  have starts : Attend P (S.position t slot) :=
    (old.phase.classify op.typed draw ends before).attend moves ends before
  obtain ⟨_,e,eq⟩ := Orbit.suffix starts ends before
  have raw := continue_on (F.line (erase (S.script t))) S.past t (bounds S.past t slot).1 e
  have num : E.beat S.past t slot+e=E.beat S.past t x.length := by
    rw [beat_read E old.phase.reached.valid,beat_read E old.phase.reached.valid]
    exact (P.proceed (Classical.choose_spec starts.2) eq ends.1).symm

  refine ⟨slot,o,e,old.old pay le,draw,moves,paid.symm,early,starts,ends,raw.symm.trans eq,?_,?_⟩
  · rcases (old.due pay le).2 with short|⟨lo,_⟩
    · exact .inl short
    have hi := drawn_early old.phase.reached.valid draw
    right
    unfold vGap at lo;unfold t at num
    omega
  intro mode
  have later := (old.due pay le).1.resolve_right mode
  rw [old.stamp,←old.phase.word]
  refine ⟨Nat.lt_of_le_of_lt old.limit later,?_⟩
  rcases (old.due pay le).2 with ⟨rfl,rfl⟩|⟨_,far⟩
  · obtain rfl := (Dispatching.ordered_base.mp draw).1
    left
    simp only [List.length_nil] at num
    omega
  right
  have end₁ := (F.line (erase v)).ordered s.δ (Nat.le_of_lt later)
  rw [Nat.add_mul,Nat.mul_assoc,Nat.add_mul,Nat.one_mul] at far
  omega

theorem VSlot.borrow (old : VSlot J E v q S w x a₀) (op : Operating J E)
    (busy : Busy J E S (x++rest v q) x.length) :
    ∃ key h d₀ slot o e, Bill J E S x (rest v q) key h d₀ slot o e := by
  obtain ⟨key,j,d₀,pay,le⟩ := busy
  have after : x.length≤j :=
    Nat.le_of_not_gt (fun lt => old.waiting.quiet pay.1 (by omega))
  rw [←Nat.add_sub_of_le after] at pay
  exact ⟨_,_,_,old.collect op pay le⟩

end Dossier
end
end GSH.Mixed.Cold

