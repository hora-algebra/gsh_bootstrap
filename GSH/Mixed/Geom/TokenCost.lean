module

public import GSH.Mixed.Geom.MeetLate

@[expose] public section

/-! A projected frame, even a passive one, has a pure open
interior. Consequently a cut avoiding every such frame may be
taken at uniformly bounded additional cost. -/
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


theorem tokenLow (F : Almanac T R s C L D) (wf : WellFormed L t)
    (h : t=l++f.emit++v) (ok : f.Admissible L) :
    GSH.Sites.Low s (F.actual t wf).observed (headAt l+1) (endAt l f) := by
  refine ⟨f.q.val,ok.positive,by have := f.q.isLt;have := F.space.align;omega,?_⟩
  intro i lo hi
  have read : ∀ z, headAt l<z → z<endAt l f → (F.actual t wf).observed z=
      (GSH.High.line R.letter f.writing ((z-headAt l:Nat):Int),none) := by
    intro z a b
    exact (signal_ext (before_end (f:=f) h a b)).trans (frame_plain (f:=f) h T R.letter a b)
  rw [read _ (by omega) hi,read _ lo (by omega),
    show i+f.q.val-headAt l=(i-headAt l)+f.q.val by omega]
  unfold endAt at hi
  exact congrArg (fun z => (z,none)) (ok.periodic R.letter _ (Nat.zero_le _) (by omega))

theorem tokenPrice (F : Almanac T R s C L D) (wf : WellFormed L t)
    (h : t=l++f.emit++v) (ok : f.Admissible L) :
    (F.line t).clock s.δ (headAt (l++f.emit))≤(F.line t).clock s.δ (headAt l)+43*s.δ := by
  have a : (F.line t).clock s.δ (endAt l f)≤
      (F.line t).clock s.δ (headAt l+1)+42*s.δ :=
    cheap (F.actual t wf) (tokenLow F wf h ok)
  have eq : headAt (l++f.emit)=endAt l f := by simp [headAt,endAt]
  rw [eq]
  have := (F.line t).at_most s.δ (Nat.le_add_right (headAt l) 1)
  have := F.space.facts
  omega

end
end GSH.Joining
