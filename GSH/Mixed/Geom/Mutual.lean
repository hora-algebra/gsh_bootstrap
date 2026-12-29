module

public import GSH.Mixed.Geom.CancelFrame

@[expose] public section

/-! An exact shared ending after independently stripping prefixes
from the two full descriptions. -/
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


/-- The same terminal list with two starting-point offsets. -/
def Mutual (L : Nat) (t u : Geom.Tape α M D g.d) (x y i j : Nat) :=
  ∃ l r w, WellFormed L l ∧ WellFormed L r ∧ WellFormed L w ∧
    t=l++w ∧ u=r++w ∧ x+headAt l=i ∧ y+headAt r=j

theorem Mutual.symm (h : Mutual L t u x y i j) : Mutual L u t y x j i := by
  obtain ⟨l,r,w,a,b,c,h,e,le,ri⟩ := h
  exact ⟨r,l,w,b,a,c,e,h,ri,le⟩

theorem Remain.shared (a : Remain L t w l x i) (b : Remain L u w r y j)
    (wf : WellFormed L w) (e : r=l++v) : Mutual L t u x y i j := by
  subst r
  obtain ⟨p,_,m,z,old,rfl,eq,d⟩ := a
  obtain ⟨q,zq,m',z',new,rfl,rfl,high⟩ := b
  rw [List.append_assoc] at eq
  have id := List.append_cancel_left eq
  subst z
  have zero : headAt v=0 := by rw [head_advance] at zq;omega
  exact ⟨m++v,m',z',old.append (drop_prior p q),new,drop_prior q wf,
    (List.append_assoc ..).symm,rfl,by rw [head_advance,zero,Nat.add_zero];exact d,high⟩

theorem overlap (left : WellFormed L l) (right : WellFormed L r)
    (a : WellFormed L l') (b : WellFormed L r') (c : WellFormed L w)
    (old : l++t=l'++w) (new : r++u=r'++w)
    (le : headAt l≤headAt l') (ri : headAt r≤headAt r') :
    Mutual L t u (headAt l) (headAt r) (headAt l') (headAt r') := by
  obtain ⟨p,h⟩ := remain old left a le
  obtain ⟨q,h'⟩ := remain new right b ri
  obtain ⟨_,z,_,_,eq,_⟩ := h.2.2
  obtain ⟨_,z',_,_,eq',_⟩ := h'.2.2
  rcases List.append_eq_append_iff.mp (eq.symm.trans eq') with ⟨v,e,_⟩|⟨v,e,_⟩
  · exact h.shared h' c e
  exact (h'.shared h c e).symm

end
end GSH.Joining
