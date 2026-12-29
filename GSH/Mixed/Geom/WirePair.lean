module

public import GSH.Mixed.Geom.WireAdvance

@[expose] public section

/-! Paired receiving episodes in the presence of external fields.
They leave identical hard assignments and identical unread wires.
A new common history may be substituted at the chosen section. -/
set_option autoImplicit false
namespace GSH.Joining
open Mixed Mixed.Cold
open GSH.Avoider GSH.Recall GSH.Mixed.Geom Geom.Tape
open scoped Classical
noncomputable section

variable {α M V D : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {t u v w l r l' r' : Geom.Tape α M D g.d} {a b i j k n m p q z : Nat}
  {F : Almanac T R s C L D} {f : Frame α M D g.d}

variable {x y i' j' z' : Nat}

variable {P : Type} {t₀ u₀ v₀ w₀ l₀ r₀ z₀ : Wire α M D P g.d}


theorem beyond_wire (h : Beyond F (Wire.bare w₀) (Wire.bare v₀) n)
    (wf : History L l) :
    (openedTape l w₀=openedTape l v₀ ∧ Through (openedTape l w₀)) ∨
    Inward F (openedTape l w₀) (openedTape l v₀) (headAt l) n := by
  simpa only [openedTape,Wire.cut] using h l wf

namespace Labels.Assigned
variable (h : Assigned F Prod.fst l w t₀ u₀ z₀ i j k n)
include h

theorem forward (fin : F.Final) (old : Earlier L t₀ v₀ r i i')
    (far : (F.line (openedTape r v₀)).clock s.δ i'+449*s.δ≤
      (F.line (openedTape r v₀)).clock s.δ q) :
    Advance F v₀ z₀ r i' k := by
  obtain ⟨p,e,wf,ok⟩ := h.left
  have length : headAt p=i+k := by
    have z := h.sender.size
    rw [←ok,headAt,mapPayload_letters] at z
    exact z
  have lo := old.revise.short fin h.sender.port.early
  apply old.advance fin e wf length h.tail h.sender.port (by decide)
  exact lo.before (q:=q) (by omega) old.segment.1

theorem backward (fin : F.Final) (new : Earlier L u₀ w₀ r' j j')
    (far : (F.line (openedTape r' w₀)).clock s.δ j'+449*s.δ≤
      (F.line (openedTape r' w₀)).clock s.δ p) :
    Advance F w₀ z₀ r' j' k := by
  obtain ⟨_,id,wf,eq⟩ := h.right
  have lo := new.revise.short fin h.receiver.early
  exact new.advance fin id wf eq h.tail h.receiver (by decide)
    (lo.before far new.segment.1)


theorem same (fin : F.Final) (last : Boundary.AtLast F)
    (old : Earlier L t₀ v₀ r i i') (new : Earlier L u₀ w₀ r' j j')
    (far : (F.line (openedTape r v₀)).clock s.δ i'+449*s.δ≤
      (F.line (openedTape r v₀)).clock s.δ q)
    (far' : (F.line (openedTape r' w₀)).clock s.δ j'+449*s.δ≤
      (F.line (openedTape r' w₀)).clock s.δ p) :
    Late F (openedTape r v₀) (openedTape r' w₀) (i'+k) (j'+k) ∧
      Wire.external v₀=Wire.external w₀ ∧ (cutSeal v₀).2=(cutSeal w₀).2 := by
  have within := h.forward fin old far
  have across := h.backward fin new far'
  exact ⟨within.readout.common across.readout fin last,
    within.remaining.trans across.remaining.symm,within.unread.trans across.unread.symm⟩

end Labels.Assigned
end
end GSH.Joining
