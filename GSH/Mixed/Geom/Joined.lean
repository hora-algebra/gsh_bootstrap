module

public import GSH.Mixed.Geom.LaterSites
public import GSH.Joining.Span

@[expose] public section

/-! On single episodes with a sufficiently late observation the
initial pieces of a common readout cannot contain earlier seals. -/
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


theorem Short.before (h : Short F t j k n)
    (far : (F.line t).clock s.δ j+(n+2)*s.δ≤(F.line t).clock s.δ q)
    (wf : WellFormed L t) : j+k<headAt t := by
  have b : (F.line t).bound≤headAt t+1 := F.within _ wf
  have := (F.line t).ordered s.δ (show min q (F.line t).bound≤headAt t+1 by omega)
  rw [frozen (F.line t) q] at far
  have := (F.line t).at_most s.δ (Nat.le_add_right (headAt t) 1)
  have := F.space.facts
  rw [Nat.add_mul] at far
  apply Nat.lt_of_not_ge
  intro e
  have := (F.line t).ordered s.δ e
  unfold Short at *
  omega

theorem opened (only : One (l++w)) (wf : WellFormed L l) (ne : w≠[]) : History L l :=
  ⟨wf,Classical.byContradiction (fun closed => only ⟨l,w,rfl,closed,ne⟩)⟩

theorem Common.late (h : Common F t u j j') (fin : F.Final) (last : Boundary.AtLast F)
    (small : L≤80*g.base) (old : One t) (new : One u)
    (far : (F.line t).clock s.δ j+102*s.δ≤(F.line t).clock s.δ q) :
    ∃ k, Short F t j k 100 ∧ Short F u j' k 100 ∧ Late F t u (j+k) (j'+k) := by
  obtain ⟨k,l,r,w,p₁,p₂,rfl,rfl,e,d,a,b,c⟩ := h
  have v := c.shorter small
  have beyond := p₁.before far ((a.shorter small).append v)
  have ne : w≠[] := fun empty => by rw [empty,List.append_nil] at beyond;omega
  refine ⟨k,p₁,p₂,?_⟩
  rw [←e,←d]
  exact Late.of_append fin last (opened old (a.shorter small) ne)
    (opened new (b.shorter small) ne) v

theorem Common.after (h : Common F t u j j') (fin : F.Final) (last : Boundary.AtLast F)
    (small : L≤80*g.base) (old : Segment L t) (new : Segment L u)
    (far : (F.line t).clock s.δ j+1000*s.δ≤(F.line t).clock s.δ q) :
    ∃ k, (F.line t).clock s.δ (j+k)≤(F.line t).clock s.δ j+1000*s.δ ∧
      Late F t u (j+k) (j'+k) := by
  obtain ⟨k,h₁,_,hit⟩ := h.late (q:=q) fin last small old.2 new.2 (by omega)
  unfold Short at h₁
  exact ⟨k,by omega,hit⟩

end
end GSH.Joining
