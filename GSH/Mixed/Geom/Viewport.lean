module

public import GSH.Mixed.Geom.Punctuate

@[expose] public section

/-! A witness, selected on a single tape, of an accessible full
tail after the initial readout range. -/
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


structure Viewport (F : Almanac T R s C L D) (t w : Geom.Tape α M D g.d)
    (j k lower upper : Nat) : Prop where
  left : ∃ l, t=l++w ∧ WellFormed L l ∧ headAt l=j+k
  right : WellFormed L w
  early : Short F t j k upper
  wide : (F.line t).clock s.δ j+lower*s.δ<(F.line t).clock s.δ (j+k)

theorem viewport (wf : WellFormed L t)
    (far : (F.line t).clock s.δ j+302*s.δ≤(F.line t).clock s.δ q) :
    ∃ k w, Viewport F t w j k 300 343 := by
  have enough : (F.line t).clock s.δ j+300*s.δ<(F.line t).clock s.δ (headAt t) := by
    rw [frozen (F.line t) q] at far
    have := (F.line t).ordered s.δ (Nat.le_trans (Nat.min_le_right q (F.line t).bound)
      (F.within t wf))
    have := (F.line t).at_most s.δ (Nat.le_add_right (headAt t) 1)
    have := F.space.facts
    omega
  obtain ⟨l,w,old,new,e,lo,hi⟩ := punctuate wf enough
  have pos := Nat.lt_of_not_ge (fun h : headAt l≤j => by
    have := (F.line t).ordered s.δ h
    omega)
  let k := headAt l-j
  have eq : j+k=headAt l := by unfold k;omega
  refine ⟨k,w,⟨l,e,old,eq.symm⟩,new,?_,?_⟩
  · unfold Short;rw [eq];omega
  rw [eq];exact lo

theorem Carries.full (fin : F.Final)
    (old : WellFormed L (l++w)) (new : WellFormed L (r++w)) :
    Carries F (l++w) (r++w) (headAt l) (headAt r) := by
  simpa only [List.append_nil] using recut (l:=l) (r:=r) (w:=w) (v:=[]) fin
    (by rw [List.append_nil];exact old) (by rw [List.append_nil];exact new) new

end
end GSH.Joining
