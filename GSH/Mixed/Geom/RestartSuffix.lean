module

public import GSH.Mixed.Geom.LaterSuffix

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open GSH.Avoider GSH.Recall GSH.Mixed.Geom Geom.Tape
open scoped Classical
noncomputable section

variable {α M V D : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {t u v w l r l' r' : Geom.Tape α M D g.d} {a b i j k n m p q z : Nat}
  {F : Almanac T R s C L D} {f : Frame α M D g.d}

variable {x y i' j' z' : Nat}


theorem Closes.trail (h : Closes L (v++t) u f)
    (ne : t≠[]) (wf : WellFormed L t) :
    ∃ r f₀, Closes L t r f₀ := by
  have out := finish_here (w:=v++t) (u:=u) (v:=[]) (f:=f)
    (by rw [List.append_nil];exact h.ending)
  rcases out.split with ⟨z,_,eq⟩|seen
  · exact (ne (List.append_eq_nil_iff.mp eq.symm).2).elim
  obtain ⟨d⟩ := seen.display wf
  exact ⟨d.pre,d.frame,d.eq.trans (List.append_nil _),d.valid,by rw [←d.kind];exact h.hard⟩

theorem lastBound.restart (ne : t≠[]) (wf : WellFormed L t)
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
    exact closed (h.trail ne wf)
  rw [lastBound.whole _ absent,lastBound.whole _ closed,head_advance,Nat.add_assoc]

theorem Almanac.Final.restart (h : F.Final) (ne : t≠[]) (wf : WellFormed L t) :
    F.stop (v++t)=headAt v+F.stop t := by
  rw [h,h,lastBound.restart ne wf F.space]

theorem Late.restart (fin : F.Final) (last : Boundary.AtLast F)
    (old : WellFormed L l) (new : WellFormed L r) (wf : WellFormed L w) (ne : w≠[]) :
    Late F (l++w) (r++w) (headAt l) (headAt r) := by
  refine ⟨l,r,w,rfl,rfl,rfl,rfl,fin,last,old.append wf,new.append wf,wf,
    rfl,rfl,pending_le _,pending_le _,?_,?_,?_⟩
  · change headAt l≤F.stop _
    rw [fin.restart ne wf]
    omega
  · change headAt r≤F.stop _
    rw [fin.restart ne wf]
    omega
  change F.stop (l++w)+headAt r=F.stop (r++w)+headAt l
  rw [fin.restart ne wf,fin.restart ne wf]
  omega

end
end GSH.Mixed.Cold
