module

public import GSH.Mixed.Geom.ReceiveView

@[expose] public section

/-! Replacing an earlier history, up to the first seal. If the
new segment has any late observations then its remaining text
is exactly the first part of the fixed readout. -/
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


structure Readout (F : Almanac T R s C L D) (t w : Geom.Tape α M D g.d)
    (i k : Nat) : Prop where
  left : ∃ l, t=l++(cutSeal w).1 ∧ History L l ∧ headAt l=i+k
  right : WellFormed L w
  short : Short F t i k 447

theorem Viewport.first (h : Viewport F t w i k m n) (fin : F.Final)
    (cap : n≤445) (new : Revises L t u i j) (past : j+k<headAt u) :
    Readout F u w j k := by
  have a := new.short fin h.early
  have b : Short F u j k 447 := by
    have := Nat.mul_le_mul_right s.δ (Nat.add_le_add_right cap 2)
    unfold Short at *
    omega
  refine ⟨?_,h.right,b⟩
  have pos : 0<k := Nat.pos_of_ne_zero (fun z => by
    have e := h.wide;rw [z,Nat.add_zero] at e;omega)
  obtain ⟨l,r,v,rfl,rfl,old,right,_,lo,eq⟩ := new
  obtain ⟨p,id,pwf,read⟩ := h.left
  rcases List.append_eq_append_iff.mp id with ⟨tail,rfl,rfl⟩|⟨tail,x,_⟩
  · rw [head_advance] at read past
    have o : History L tail :=
      ⟨drop_prior old pwf,blank_before (w:=w) (by omega)⟩
    have length : headAt (r++tail)=j+k := by rw [head_advance];omega
    exact ⟨r++tail,by rw [clear o.2,List.append_assoc],right.next o,length⟩
  rw [x,head_advance] at lo
  omega

theorem Viewport.long (h : Viewport F t w i k m n) (fin : F.Final)
    (cap : n≤445) (new : Revises L t u i j)
    (far : (F.line u).clock s.δ j+449*s.δ≤(F.line u).clock s.δ q) :
    Readout F u w j k := by
  have a := new.short fin h.early
  have c := Nat.mul_le_mul_right s.δ (Nat.add_le_add_right cap 4)
  exact h.first fin cap new (a.before (q:=q) (Nat.le_trans (Nat.add_le_add_left c _) far)
    new.segment.1)

theorem Readout.common (a : Readout F t w i k) (b : Readout F u w j k)
    (fin : F.Final) (last : Boundary.AtLast F) : Late F t u (i+k) (j+k) := by
  obtain ⟨_,rfl,l,le⟩ := a.left
  obtain ⟨_,rfl,r,ri⟩ := b.left
  rw [←le,←ri]
  exact Late.of_append fin last l r a.right.split.1

end
end GSH.Joining
