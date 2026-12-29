module

public import GSH.Mixed.Geom.WireSlot

@[expose] public section

/-! Two legal starts on an assigned wire, including a restart
whose preceding hard straddles the nominal high contact. -/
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


structure WireMeet (F : Almanac T R s C L D)
    (v₀ w₀ : Wire α M D P g.d) (l r : Geom.Tape α M D g.d)
    (i j : Nat) : Prop where
  same : Late F (openedTape l v₀) (openedTape r w₀) i j
  outside : Wire.external v₀=Wire.external w₀
  unread : (cutSeal v₀).2=(cutSeal w₀).2

theorem Advance.pair (old : Advance F v₀ z₀ l i k) (new : Advance F w₀ z₀ r j m)
    (fin : F.Final) (last : Boundary.AtLast F) :
    WireMeet F v₀ w₀ l r (i+k) (j+m) := by
  refine ⟨?_,old.remaining.trans new.remaining.symm,old.unread.trans new.unread.symm⟩
  obtain ⟨l',a,e,b⟩ := old.front
  obtain ⟨r',c,d,h⟩ := new.front
  rw [e,d,←b,←h]
  exact Late.of_append fin last a c (old.tail.split.1.map Prod.fst)

namespace Labels.Assigned
variable (h : Assigned F Prod.fst l w t₀ u₀ z₀ i j k n)
include h

theorem anchored (fin : F.Final) (new : Anchor F u₀ w₀ r' j a)
    (far : (F.line (openedTape r' w₀)).clock s.δ (headAt r'+(j-a))+449*s.δ≤
      (F.line (openedTape r' w₀)).clock s.δ p) :
    Advance F w₀ z₀ r' (headAt r'+(j-a)) (j+k-max j a) := by
  obtain ⟨_,id,wf,len⟩ := h.right
  exact new.advance fin id wf len h.tail h.receiver (by decide) (by decide) far

theorem realigned (fin : F.Final) (last : Boundary.AtLast F)
    (old : Earlier L t₀ v₀ r i i') (new : Anchor F u₀ w₀ r' j a)
    (far : (F.line (openedTape r v₀)).clock s.δ i'+449*s.δ≤
      (F.line (openedTape r v₀)).clock s.δ q)
    (far' : (F.line (openedTape r' w₀)).clock s.δ (headAt r'+(j-a))+449*s.δ≤
      (F.line (openedTape r' w₀)).clock s.δ p) :
    WireMeet F v₀ w₀ r r' (i'+k) (headAt r'+(j+k-a)) := by
  rw [show headAt r'+(j+k-a)=headAt r'+(j-a)+(j+k-max j a) by omega]
  exact (h.forward fin old far).pair (h.anchored fin new far') fin last

end Labels.Assigned
end
end GSH.Joining

