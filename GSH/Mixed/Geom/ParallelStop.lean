module

public import GSH.Mixed.Geom.LowTail
public import GSH.Boundary.Right
public import GSH.Mixed.Domain

@[expose] public section

/-! A well-formed receiving suffix computes its exact stopping gap
relative to any preceding open history. This is valid if there are
several further seals or none. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open GSH.Avoider GSH.Recall GSH.Mixed.Geom Geom.Tape
open scoped Classical
noncomputable section

variable {α M V D : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {t u v w l r l' r' : Geom.Tape α M D g.d} {a b i j k n m p q z : Nat}
  {F : Almanac T R s C L D} {f : Frame α M D g.d}


theorem Closes.prepend (h : Closes L t u f) (v : Geom.Tape α M D g.d) :
    Closes L (v++t) (v++u) f :=
  ⟨by rw [h.ending,List.append_assoc],h.valid,h.hard⟩

theorem Closes.drop (h : Closes L (v++t) u f)
    (empty : seals v=0) (wf : WellFormed L t) :
    ∃ r f₀, Closes L t r f₀ := by
  have out := finish_here (w:=v++t) (u:=u) (v:=[]) (f:=f)
    (by rw [List.append_nil];exact h.ending)
  rcases out.split with ⟨_,⟨_,eq,_⟩,_⟩|seen
  · rw [eq,seals_append,seals_cons,Symbol.isSeal,ite_eq_left h.hard] at empty
    omega
  obtain ⟨d⟩ := seen.display wf
  exact ⟨d.pre,d.frame,d.eq.trans (List.append_nil _),d.valid,by rw [←d.kind];exact h.hard⟩

theorem lastBound.prepend (empty : seals v=0) (wf : WellFormed L t)
    (space : Wide s g.d L) :
    lastBound s L (v++t)=headAt v+lastBound s L t := by
  by_cases closed : ∃ u f, Closes L t u f
  · obtain ⟨u,f,h⟩ := closed
    rw [lastBound.last (h.prepend v),lastBound.last h,halt,halt,head_advance]
    have := f.startTrim.isLt
    have := space.facts
    have := space.large
    omega
  have absent : ¬∃ u f, Closes L (v++t) u f := by
    rintro ⟨u,f,h⟩
    exact closed (h.drop empty wf)
  rw [lastBound.whole _ absent,lastBound.whole _ closed,head_advance,Nat.add_assoc]

theorem Almanac.Final.prepend (h : F.Final) (empty : seals v=0) (wf : WellFormed L t) :
    F.stop (v++t)=headAt v+F.stop t := by
  rw [h,h,lastBound.prepend empty wf F.space]

theorem Almanac.Final.head (h : F.Final) (empty : seals v=0) (wf : WellFormed L t) :
    headAt v≤F.stop (v++t) := by
  rw [h.prepend empty wf]
  omega

end
end GSH.Mixed.Cold
