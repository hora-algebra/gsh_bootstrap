module

public import GSH.Mixed.SharedFresh
public import GSH.Mixed.Prefill

@[expose] public section

/-!
Removing the consumed part x of the current epoch, at a
canonical point. The two sets of application keys differ by
the symbol length of x. The position of every ordered zero
operation relative to the following fresh key is preserved.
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


structure Passage (F : Almanac T R s C L (Record D₀ M V b Aux))
    (S : RegisterState α M V D₀ b Aux g.d)
    (x : Incidence.Program α M V D₀ b Aux g.d)
    (S₁ : RegisterState α M V D₀ b Aux g.d)
    (t : Incidence.Program α M V D₀ b Aux g.d) : Prop where
  ok : Almanac.permitted L (S.script (x++t))
  openPath : seals x=0
  cut : Canonical x
  pair : Coupled F S₁.first (S.script (x++t)) (S₁.script t)

namespace Passage
variable (h : Passage F S x S₁ t)
include h


theorem valid : Almanac.permitted L (S₁.script t) := h.pair.valid.mp h.ok

theorem base : S₁.first=S.first+headAt x := by
  have e := h.pair.size
  simp only [script,length_at,head_advance] at e
  unfold first;omega

theorem atCut : S.position (x++t) x.length=S₁.first := by
  rw [position,Journal.cut,h.base];rfl

theorem after : S.first≤S₁.first := by rw [h.base];omega

theorem pos (j : Nat) : S.position (x++t) (x.length+j)=S₁.position t j := by
  have e : headAt S₁.past=headAt S.past+headAt x := h.base
  rw [position,position,point,point,gap.after,e,Nat.add_assoc]

theorem same (j : Nat) : point S.past (x++t) (x.length+j)=point S₁.past t j := h.pos j

theorem canonical (i : Nat) : FirstGap (x++t) (x.length+i) ↔ FirstGap t i := by
  simp only [FirstGap,List.length_append,Nat.add_le_add_iff_left,List.take_append,
    List.take_of_length_le (Nat.le_add_right x.length i),Nat.add_sub_cancel_left,
    h.cut.add]

theorem closed : Through (x++t) ↔ Through t := by
  constructor
  · intro u
    have p : 0<t.length := by
      have a := u.count
      rw [seals_append,h.openPath] at a
      have y : t≠[] := fun z => by rw [z,seals_nil] at a;contradiction
      exact List.length_pos_iff.mpr y
    exact Hot.ending p u
  rintro ⟨s,j,k,z,rfl,c,w⟩
  exact ⟨x++s,j,k,z,by simp,by rw [seals_append,h.openPath,c],w⟩

theorem finalCharge (J : Dispatching F) :
    J.balance S.past (x++t)=J.balance S₁.past t := by
  unfold Dispatching.balance
  have a : erase (attach S.past (x++t))=erase (attach S₁.past t) := h.pair.text
  have b : headAt (attach S.past (x++t))=headAt (attach S₁.past t) := h.pair.size
  rw [h.closed,a,b]

theorem travel (k j : Nat) (o : Ticket p M V) :
    F.Travel S.past (x++t) (x.length+k) (x.length+j) o ↔ F.Travel S₁.past t k j o := by
  let C := h.pair
  have l : S₁.first≤S₁.position t k := (bounds S₁.past t k).1
  simp only [Almanac.Travel,Almanac.Normal,Almanac.Ending,h.canonical,h.closed,
    List.length_append,Nat.add_left_cancel_iff]
  change (Almanac.permitted L (S.script (x++t)) ∧ _ ∧ _ ∧
    ((_ ∧ Attend (F.changed (S.script (x++t))) (S.position (x++t) _) ∧
      Aim.Moves _ (F.changed (S.script (x++t))) _ (S.position (x++t) _)
      (S.position (x++t) _)) ∨
      (_ ∧ _ ∧ Aim.Closes _ (F.changed (S.script (x++t))) (S.position (x++t) _)))) ↔ _
  rw [C.valid,h.pos,h.pos,C.attend l,C.moves l,C.closes l]
  rfl

omit h in
theorem ordered (x t : Incidence.Program α M V D₀ b Aux g.d) (k j : Nat) :
    Ordered T (x++t) (x.length+k) (x.length+j)=Ordered T t k j := by
  rw [Ordered,Ordered,List.take_append,List.take_of_length_le (Nat.le_add_right x.length j),
    Nat.add_sub_cancel_left,←List.drop_drop,List.drop_left]

end Passage

end Dossier
end
end GSH.Mixed.Cold

