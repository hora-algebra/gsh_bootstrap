module

public import GSH.Mixed.Geom.Revised

@[expose] public section

/-! A short span reaching identical late data unless an episode
has already terminated. The two prefixes can have different
lengths and different ordered zero-width content. -/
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

variable {t' u' : Geom.Tape α M D g.d}

def Meet (F : Almanac T R s C L D) (t u : Geom.Tape α M D g.d) (i j : Nat) :=
  Segment L t ∧ Segment L u ∧ ∃ k, Pair F t u i j k 102 ∧
    (i+k<headAt t → j+k<headAt u → Late F t u (i+k) (j+k))

theorem Mutual.early (h : Mutual L t u x y i j)
    (fin : F.Final) (last : Boundary.AtLast F)
    (left : History L l) (right : History L r)
    (a : x+i'=i+headAt l) (b : y+j'=j+headAt r)
    (lo : i'<headAt (l++(cutSeal t).1)) (hi : j'<headAt (r++(cutSeal u).1)) :
    Late F (l++(cutSeal t).1) (r++(cutSeal u).1) i' j' := by
  obtain ⟨m,v,w,mwf,vwf,wwf,rfl,rfl,hx,hy⟩ := h
  rw [head_advance] at lo hi
  have p : History L m := ⟨mwf,blank_before (w:=w) (by omega)⟩
  have q : History L v := ⟨vwf,blank_before (w:=w) (by omega)⟩
  rw [clear p.2,clear q.2]
  have e := Late.of_append fin last (left.next p) (right.next q) wwf.split.1
  rw [List.append_assoc,List.append_assoc,head_advance,head_advance,
    show headAt l+headAt m=i' by omega,show headAt r+headAt v=j' by omega] at e
  exact e

theorem Common.revise (h : Common F t u i j) (fin : F.Final) (last : Boundary.AtLast F)
    (small : L≤80*g.base) (old : Revises L t t' i i') (new : Revises L u u' j j') :
    Meet F t' u' i' j' := by
  obtain ⟨k,p₁,p₂,w,lx,rx,e,d,a,b,wf,pwf,c⟩ := h
  refine ⟨old.segment,new.segment,k,⟨old.short fin lx,new.short fin rx⟩,?_⟩
  obtain ⟨l,r,v,rfl,rfl,lwf,p,_,le,eq⟩ := old
  obtain ⟨l',r',v',rfl,rfl,rwf,q,_,ri,eq'⟩ := new
  have z := overlap lwf rwf (wf.shorter small) (pwf.shorter small)
    (c.shorter small) e d (by omega) (by omega)
  exact z.early fin last p q (by omega) (by omega)

end
end GSH.Joining
