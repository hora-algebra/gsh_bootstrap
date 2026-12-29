module

public import GSH.Intervals.Overlap

@[expose] public section

/-! A passive output may be unknown on the very last strip
of the prefix. Before that strip its entire frame is known. -/
set_option autoImplicit false
namespace GSH.Intervals
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Avoider Recall
open scoped Classical
noncomputable section
variable {A M Y : Type} {d i j u v z n : Nat}
    {a b c t t' l r : Tape A M Y d}
variable {L : Nat} {B B' : Basis A M Y d} {f f' : Frame A M Y d}
variable {h : A} {k : Geom.Kind} {m : Fin (3*d+1)} {y : Y}

theorem settled (w : Smooth h t t' z)
    (eq : t=l ++ .output m k y::r) (early : headAt l+4*d<z) :
    ∃ r', t'=l ++ .output m k y::r' := by
  obtain ⟨p,v,w,rfl,rfl,q,_,_⟩ := w
  rcases List.append_eq_append_iff.mp eq with ⟨u,e,s⟩|⟨u,e,s⟩
  · have out : Finished v (width u) k m y r := ⟨u,s,rfl⟩
    have := (q.exits out).1
    rw [e,head_advance] at early
    unfold width headAt at *
    omega
  cases u with
  | nil =>
    rw [List.append_nil] at e
    have out : Finished v 0 k m y r := ⟨[],s.symm,rfl⟩
    have := (q.exits out).1
    rw [e] at this
    omega
  | cons σ u =>
    rw [List.cons_append] at s
    have eq := (List.cons.inj s).1
    subst σ
    exact ⟨u++w,by rw [e,List.append_assoc,List.cons_append]⟩

theorem Piece.stable (p : Piece L t i j B) (w : Smooth h t t' z)
    (early : j+4*d<z) : Piece L t' i j B := by
  obtain ⟨a,l,f,r,e,y,rfl,rfl,rfl⟩ := p
  have late : headAt (l++f.interior)+4*d<z := by
    rw [head_advance]
    simpa only [headAt,endAt,Frame.letters_interior] using early
  rw [Frame.emit,←List.append_assoc l,List.append_assoc] at e
  obtain ⟨r',q⟩ := settled (l:=l++f.interior) w e late
  refine ⟨a,l,f,r',?_,y,rfl,rfl,rfl⟩
  rw [Frame.emit,←List.append_assoc l,List.append_assoc]
  exact q

end
end GSH.Intervals
