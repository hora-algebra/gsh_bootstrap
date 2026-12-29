module

public import GSH.Survey.Policy

@[expose] public section

/-! Two independent symbol cuts at the specified letter
coordinates. This includes passive frames and coincident
zero-width operations in their original order. -/
set_option autoImplicit false
namespace GSH.Intervals
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Avoider Recall
open scoped Classical
noncomputable section
variable {A M Y : Type} {d i j u v z n : Nat}
    {a b c t t' l r : Tape A M Y d}

variable {f : Tape A M Y d → Tape A M Y d → Tape A M Y d → Prop}

def change (f : Tape A M Y d → Tape A M Y d → Tape A M Y d → Prop)
    (x y z : Tape A M Y d) :=
  ∃ a b, x++y=a++b ∧ headAt x=headAt a ∧ f a b z

theorem blank : Observable (fun t : Tape A M Y d => headAt t=0) :=
  (Observable.gap_cap 1).by_equal (fun t u h => propext (by unfold headAt;omega))

theorem change_tri (reg : Tri f) : Tri (change f) := by
  let q := (Tri.central (blank (A:=A) (Y:=Y) (M:=M) (d:=d))).tail
  have before := (q.two reg.interior And).left
  have after := (q.two reg.head And).middle
  apply (before.two after Or).congr
  intro x y z
  apply propext
  constructor
  · rintro (⟨a,b,rfl,e,p⟩|⟨a,b,rfl,e,p⟩)
    · exact ⟨_,_,List.append_assoc ..,by rw [head_advance,e,Nat.add_zero],p⟩
    · exact ⟨_,_,(List.append_assoc ..).symm,by rw [head_advance,e,Nat.add_zero],p⟩
  rintro ⟨a,b,e,h,p⟩
  rcases List.append_eq_append_iff.mp e with ⟨w,rfl,rfl⟩|⟨w,rfl,rfl⟩
  · rw [head_advance] at h
    exact .inr ⟨_,_,rfl,by omega,p⟩
  rw [head_advance] at h
  exact .inl ⟨_,_,rfl,by omega,p⟩


def atCuts (f : Tape A M Y d → Tape A M Y d → Tape A M Y d → Prop)
    (t : Tape A M Y d) (i j : Nat) :=
  i<j ∧ ∃ a b c, t=a++b++c ∧ i=headAt a ∧ j=headAt (a++b) ∧ f a b c

theorem lift (reg : Tri f) : Arc (atCuts f) := by
  have e := (change_tri (change_tri reg).rotate).rotate.rotate
  apply ((Arc.positive (α:=A) (D:=Y) (M:=M) (d:=d)).marks.two e And).congr
  intro x y z
  apply propext
  constructor
  · rintro ⟨lt,y',z',h,p,a,b,q,k,r⟩
    refine ⟨lt,a,b,z',?_,k,?_ ,r⟩
    · rw [List.append_assoc,h,←List.append_assoc,q]
    rw [←q,head_advance,head_advance,p]
  rintro ⟨lt,a,b,c,h,p,q,r⟩
  rw [List.append_assoc] at h
  rcases List.append_eq_append_iff.mp h with ⟨w,g,k⟩|⟨w,g,k⟩
  · rw [g,head_advance,head_advance] at q
    exact ⟨lt,w,c,k,by omega,a,b,g.symm,p,r⟩
  have h := congrArg headAt g
  rw [head_advance (a++b)] at h
  exact (Nat.not_lt.mpr (by omega) lt).elim

end
end GSH.Intervals
