module

public import GSH.Mixed.Geom.Viewport

@[expose] public section

/-! Every completion paired to the donor captures the same
unrestricted suffix from the single donor's chosen coordinate.
The two prices use the actual charts of their own full words. -/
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


theorem Common.receive (same : Common F t u j j') (fin : F.Final)
    (small : L≤80*g.base) (view : Viewport F t w j k 300 343) :
    Viewport F u w j' k 198 445 := by
  obtain ⟨i,l,r,v,z,z',rfl,rfl,b,c,old,new,wf⟩ := same
  obtain ⟨m,h,e,q⟩ := view.left
  have p := view.early
  have wide := view.wide
  have vl := old.shorter small
  have vr := new.shorter small
  have vw := wf.shorter small
  have left := vl.append vw
  have right := vr.append vw
  unfold Short at *
  have lo : i<k := by
    apply Nat.lt_of_not_ge
    intro late
    have := (F.line (l++v)).ordered s.δ (Nat.add_le_add_left late j)
    omega
  have a := (Carries.full fin left right).price (j:=j+i) (j':=j'+i) (by omega) (by omega) (k-i)
  have d := (Carries.full fin right left).price (j:=j'+i) (j':=j+i) (by omega) (by omega) (k-i)
  rw [show j+i+(k-i)=j+k by omega,show j'+i+(k-i)=j'+k by omega] at a d
  have := (F.line (l++v)).ordered s.δ (Nat.le_add_right j i)
  have := (F.line (r++v)).ordered s.δ (Nat.le_add_right j' i)
  refine ⟨?_,view.right,by unfold Short;omega,by omega⟩
  rcases List.append_eq_append_iff.mp h with ⟨tail,rfl,rfl⟩|⟨tail,h',_⟩
  · rw [head_advance] at q
    have vtail : WellFormed L tail := drop_prior vl e
    have mid : headAt (r++tail)=j'+k := by rw [head_advance];omega
    exact ⟨r++tail,(List.append_assoc ..).symm,vr.append vtail,mid⟩
  rw [h',head_advance] at b
  omega

end
end GSH.Joining
