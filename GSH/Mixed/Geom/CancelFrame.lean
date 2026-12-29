module

public import GSH.Mixed.Geom.Carried

@[expose] public section

/-! Cutting at an entire frame does not depend on how a
well-formed description is parsed. That remains true for frames
of zero displayed width. -/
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


theorem drop_letter {a : α}
    (wf : WellFormed L ((.letter a)::t)) : WellFormed L t := by
  cases wf
  assumption

theorem drop_frame (wf : WellFormed L (f.emit++t)) : WellFormed L t := by
  have z := finish_here (w:=f.emit++t) (u:=[]) (v:=t) (f:=f) rfl
  obtain ⟨d⟩ := z.display wf
  exact d.suffix_ok

theorem drop_prior (left : WellFormed L l)
    (wf : WellFormed L (l++w)) : WellFormed L w := by
  induction left with
  | nil => exact wf
  | letter _ _ ih => exact ih (drop_letter wf)
  | frame _ _ ih =>
    rw [List.append_assoc] at wf
    exact ih (drop_frame wf)

/-- Retention across equal-coordinate cuts, including any
intervening string of zero-width frames. -/
def Remain (L : Nat) (t w c : Geom.Tape α M D g.d) (x i : Nat) :=
  WellFormed L c ∧ headAt c=0 ∧ ∃ m z, WellFormed L m ∧
    t=m++z ∧ w=c++z ∧ x+headAt m=i

theorem remain (same : l++t=r++w) (old : WellFormed L l)
    (next : WellFormed L r) (le : headAt l≤headAt r) :
    ∃ c, Remain L t w c (headAt l) (headAt r) := by
  rcases List.append_eq_append_iff.mp same with ⟨z,eq,e⟩|⟨z,eq,e⟩
  · subst r
    exact ⟨[],.nil,rfl,z,w,drop_prior old next,e,rfl,(head_advance ..).symm⟩
  subst l
  rw [head_advance] at le
  exact ⟨z,drop_prior next old,by omega,[],t,.nil,rfl,e,
    by rw [head_advance];change _+0=_;omega⟩

end
end GSH.Joining
