module

public import GSH.Intervals.Opening

@[expose] public section

/-! Two matching positive intervals sharing an interior
letter must be the same occurrence. This uses syntax only. -/
set_option autoImplicit false
namespace GSH.Intervals
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Avoider Recall
open scoped Classical
noncomputable section
variable {A M Y : Type} {d i j u v z n : Nat}
    {a b c t t' l r : Tape A M Y d}
variable {L : Nat} {B B' : Basis A M Y d} {f f' : Frame A M Y d}

theorem prior (e : l++f.emit=r++f'.emit++c) (seen : headAt l<endAt r f') :
    l++f.emit=r++f'.emit := by
  have h := finish_here e
  rcases h.split with ⟨_,b,_⟩|b
  · have lo : endAt r f'≤headAt l := Int.ofNat_le.mp b.bounds.2
    omega
  rw [b.emit.2.2.2.2,List.append_nil] at e
  exact e

theorem overlap (e : l++f.emit++a=r++f'.emit++b) (seen : headAt l<endAt r f')
    (seen' : headAt r<endAt l f) :
    l++f.emit=r++f'.emit := by
  rcases List.append_eq_append_iff.mp e with ⟨w,k,_⟩|⟨w,k,_⟩
  · exact (prior k seen').symm
  exact prior k seen

theorem Piece.same (a : Piece L t i j B) (b : Piece L t u v B')
    (seen : i<v) (seen' : u<j) :
    i=u ∧ j=v ∧ B.val.q=B'.val.q ∧ B.val.startTrim=B'.val.startTrim ∧
    B.val.endTrim=B'.val.endTrim ∧ B.val.payload=B'.val.payload := by
  obtain ⟨_,l,f,a,h,_,rfl,rfl,rfl⟩ := a
  obtain ⟨_,r,f',b,k,_,rfl,rfl,rfl⟩ := b
  have eq := overlap (h.symm.trans k) seen seen'
  obtain ⟨rfl,p,q⟩ := recover eq
  have y := congrArg headAt eq
  rw [end_eq,end_eq] at y
  have t : f.closing=f'.closing := by
    have s := congrArg List.getLast? (List.append_cancel_left eq :
      f.interior++[f.closing]=f'.interior++[f'.closing])
    simpa using s
  obtain ⟨a,_,b⟩ := Symbol.output.inj t
  exact ⟨rfl,y,p,q,a,b⟩

end
end GSH.Intervals
