module

public import GSH.Mixed.Geom.TokenCost

@[expose] public section

/-! Cutting after crossing a specified clock threshold. The cut
is independent of any other proposed completion. -/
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


def EndPieces (F : Almanac T R s C L D) (t l v : Geom.Tape α M D g.d) (p : Nat) :=
  WellFormed L l ∧ WellFormed L v ∧ t=l++v ∧
    p<(F.line t).clock s.δ (headAt l) ∧
    (F.line t).clock s.δ (headAt l)≤p+43*s.δ

theorem threshold (F : Almanac T R s C L D) (wf : WellFormed L t)
    (enough : p<(F.line t).clock s.δ (headAt t))
    (lit : WellFormed L w) (start : WellFormed L l) (h : t=l++w)
    (early : (F.line t).clock s.δ (headAt l)≤p) :
    ∃ r v, EndPieces F t r v p := by
  induction lit generalizing l with
  | nil => rw [List.append_nil] at h;rw [h] at enough;subst t;omega
  | @letter c w tail ih =>
    let r := l++[Symbol.letter c]
    have first : WellFormed L r := start.append (.letter c .nil)
    have eq : t=r++w := by simpa only [r,List.append_assoc,List.singleton_append] using h
    by_cases more : (F.line t).clock s.δ (headAt r)≤p
    · exact ih first eq more
    have len : headAt r=headAt l+1 := by rw [show r=l++[Symbol.letter c] from rfl,head_advance];rfl
    have := F.space.facts
    have := (F.line t).at_most s.δ (Nat.le_add_right (headAt l) 1)
    exact ⟨r,w,first,tail,eq,by omega,by rw [len];omega⟩
  | @frame f w ok tail ih =>
    rw [←List.append_assoc] at h
    have first := start.append (WellFormed.emit ok)
    by_cases more : (F.line t).clock s.δ (headAt (l++f.emit))≤p
    · exact ih first h more
    have := tokenPrice F wf h ok
    exact ⟨_,_,first,tail,h,by omega,by omega⟩

theorem punctuate (wf : WellFormed L t) (enough : p<(F.line t).clock s.δ (headAt t)) :
    ∃ l w, EndPieces F t l w p :=
  threshold F wf enough wf .nil rfl (Nat.zero_le _)

end
end GSH.Joining
