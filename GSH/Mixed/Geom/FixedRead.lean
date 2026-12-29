module

public import GSH.Mixed.Geom.ResetPast

@[expose] public section

/-! The fixed donor suffix and its use through arbitrary common
epoch choices. The original history and full word may contain
any number of preceding seals. -/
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


theorem select_readout (fin : F.Final) (wf : WellFormed L t) (wf' : WellFormed L u)
    (room : inwardSpace s g C n) (many : 302≤n)
    (h : Protected R t u j (Trial.reach g)) :
    ∃ k l w, CommonCut F t l w j k := by
  obtain ⟨q,_,_,_,_,_,_,paid⟩ := h.inward fin room wf wf' (Nat.le_refl _)
  apply fixed_view (q:=q) wf
  have := Nat.mul_le_mul_right s.δ many
  omega

def Beyond (F : Almanac T R s C L D) (w v : Geom.Tape α M D g.d) (n : Nat) :=
  ∀ r, History L r →
    ((r++(cutSeal w).1=r++(cutSeal v).1) ∧ Through (r++(cutSeal w).1)) ∨
    Inward F (r++(cutSeal w).1) (r++(cutSeal v).1) (headAt r) n

namespace CommonCut
variable (h : CommonCut F t l w j k)
include h

theorem reset (fin : F.Final) (next : CommonCut F u l v j k)
    (paid : Inward F t u j (n+345)) :
    Beyond F w v n := by
  intro r new
  have low := h.port.early
  unfold Short at low
  rw [←h.size,h.whole] at low
  rw [h.whole,next.whole] at paid
  have pay : (F.line (l++w)).clock s.δ (headAt l)+(n+2)*s.δ≤
      (F.line (l++w)).clock s.δ j+(n+345)*s.δ := by
    rw [Nat.add_mul,Nat.add_mul];omega
  have fair := inward_reset fin h.port.right next.port.right h.prefix_ok new.1 pay paid
  simpa only [clear new.2] using inward_first fin
    (new.1.append h.port.right) (new.1.append next.port.right) fair


theorem forward (fin : F.Final) (next : WellFormed L u)
    (watched : Inward F t u j (n+345)) (small : L≤80*g.base) (pair : Common F u v j j') :
    ∃ z, CommonCut F u l z j k ∧ Viewport F v z j' k 198 445 ∧ Beyond F w z n := by
  obtain ⟨z,p,q⟩ := h.fixed_tail fin next watched (by omega) small pair
  exact ⟨z,p,q,h.reset fin p watched⟩

theorem protected_forward (fin : F.Final) (next : WellFormed L u)
    (room : inwardSpace s g C (n+345)) (cover : Protected R t u j (Trial.reach g))
    (small : L≤80*g.base) (pair : Common F u v j j') :
    ∃ z, CommonCut F u l z j k ∧ Viewport F v z j' k 198 445 ∧ Beyond F w z n :=
  h.forward fin next (cover.inward fin room h.whole_ok next (Nat.le_refl _)) small pair

end CommonCut
end
end GSH.Joining
