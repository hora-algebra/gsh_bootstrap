module

public import GSH.Intervals.Lift
public import GSH.Mixed.SpotRead

@[expose] public section

/-! A complete positive-length frame, without any condition
on the low incidence or the number of passive neighbors. -/
set_option autoImplicit false
namespace GSH.Intervals
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Avoider Recall
open scoped Classical
noncomputable section
variable {A M Y : Type} {d i j u v z n : Nat}
    {a b c t t' l r : Tape A M Y d}
variable {L : Nat} {B B' : Basis A M Y d} {f f' : Frame A M Y d}

def Piece (L : Nat) (t : Tape A M Y d) (i j : Nat) (B : Basis A M Y d) :=
  i<j ∧ ∃ l f r, t=l++Frame.emit f++r ∧ Frame.Admissible L f ∧
    headAt l=i ∧ endAt l f=j ∧ Basis.erase f=B

theorem end_eq (l : Tape A M Y d) (f : Frame A M Y d) :
    headAt (l++f.emit)=endAt l f := by
  rw [head_advance]
  simp only [endAt,headAt,Frame.letters_emit]

namespace Piece

theorem recognize (L : Nat) (B : Basis A M Y d) :
    Arc (fun t i j => Piece L t i j B) := by
  apply (lift (Tri.central (slab_at B L))).iff
  intro t i j _ _
  constructor
  · rintro ⟨h,l,_,r,rfl,rfl,rfl,n,v,rfl⟩
    exact ⟨h,_,_,_,rfl,v,rfl,(end_eq _ _).symm,Spot.origin ..⟩
  rintro ⟨h,l,f,r,rfl,g,rfl,rfl,rfl⟩
  exact ⟨h,_,_,_,rfl,rfl,(end_eq _ _).symm,_,g,rfl⟩

theorem inside (p : Piece L t i j B) : j≤headAt t := by
  obtain ⟨_,a,f,b,rfl,_,_,rfl,_⟩ := p
  rw [head_advance,end_eq]
  omega

theorem end_info (p : Piece L t i j B) :
    ∃ r, Finished t j B.val.kind B.val.endTrim B.val.payload r := by
  obtain ⟨_,a,f,b,e,_,_,rfl,rfl⟩ := p
  exact ⟨_,finish_here e⟩

end Piece
end
end GSH.Intervals
