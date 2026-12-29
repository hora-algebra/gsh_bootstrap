module

public import GSH.Mixed.HHHistory
public import GSH.Mixed.SpeakerAdmit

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

variable {lamp : GSH.Orbit.Lamp α} {Z : D₀.E.Coarse lamp.k}
    {σ : Echo U}

variable {x' y' : Incidence.Program α M V D₀ b Aux g.d}
    {z₁ z₂ : V} {Θ : Nat} {k' a₀ c₀ : Nat}

variable {k₀ k₁ x₀ x₁ c₁ h₀ h₁ i₀ i₁ j₀ j₁ index : Nat}
  {role : Control.Role} {u' : Start p M V} {o o' : Ticket p M V}
  {e₀ : EarlierOrder p M V} {z₃ z₄ : V}


namespace HHSeam
variable (h : HHSeam J E w v q q' j j' l l' r r')
include h


theorem quiet (old : SharedPast E w v q q' j j' x₀ x₁ u u')
    (e : PairAt q q' j j' i i') (good : Notice.quiet E w x₀ role i) :
    Notice.quiet E v x₁ role i' := by
  intro y a' c' l₀ own early later pass
  by_cases lo : q'≤a'.output
  · obtain ⟨a,c,known,ax,cx,_,same⟩ := h.symm.owner own lo
    have a₀ := ax.symm
    have c₀ := cx.symm
    have lt : x₀≤a.output := by
      rcases old with ⟨v,_,_⟩|⟨_,t,_⟩
      · exact Nat.le_trans v a₀.left
      exact (t.le a₀).mpr l₀
    have := h.blocks e
    have := h.blocks a₀
    have := h.blocks c₀
    exact good y a c lt known (by omega) (by omega) (same.mp pass)
  have ll : block (F.changed v) a'.output≤block (F.changed v) q' :=
    (F.changed v).label_mono (by omega)
  have u₀ : block (F.changed v) q'≤block (F.changed v) i' :=
    (F.changed v).label_mono e.right
  exact h.horizon.new.barren _ _ own (by omega) (by omega) pass

theorem ahead (ok : Equipped J E) (now : PairAt q q' j j' c₀ c₁)
    (last : PairAt q q' j j' h₀ h₁) (mark : DisclosureAt U ((j':Int)-j) m₀ m₁)
    (seen : m₀.present) {gen : Bool}
    (check : Notice.forward E w m₀ role c₀ h₀ gen) :
    Notice.forward E v m₁ role c₁ h₁ gen := by
  intro i' before stop yes hidden needed
  have lo : q'≤i' := by
    have := now.right
    rcases before with x|x <;> omega
  obtain ⟨i,e,_,d⟩ := h.symm.active ok lo yes
  have key := e.symm
  have sig := (h.disclose ok key (d.present.mp yes)).2
  have b := h.blocks key
  have c := h.blocks now
  have l₀ := h.blocks last
  have first : Notice.first role c₀ i := by
    rw [Notice.first,now.lt key,show (c₀=i) ↔ (c₁=i') from ?_]
    · exact before
    have := key.le now
    have := now.le key
    omega
  have pace : ¬(Queue.crossed role (E.announce w i).isSlot ∧
      block (F.changed w) i≤block (F.changed w) c₀+E.times.near) := by
    rw [sig.slot]
    exact fun x => hidden ⟨x.1,by omega⟩
  have test : ¬Notice.excused gen (block (F.changed w) h₀)
      (block (F.changed w) i) (E.announce w i) := by
    rw [Notice.excused,sig.slot]
    exact fun x => needed ⟨x.1,x.2.1,by omega⟩
  obtain ⟨le,s⟩ := check i first ((key.lt last).mpr stop) (d.present.mp yes) pace test
  have := mark.life
  exact ⟨by omega,(same_signed (mark.row seen) (sig.column (d.present.mp yes))).mp s⟩


end HHSeam
end
end GSH.Mixed.Cold
