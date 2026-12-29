module

public import GSH.Mixed.Geom.CommonEnds

@[expose] public section

/-!
Recover the right list, in coordinates relative to two distinct
contacts, including possible unresolved compulsory bits. Only the
first such bit on the visible site list may be unresolved.
-/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.Recall
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {B : Timeline T R s C L D'}
  {a b k x y z i n t u : Nat} {P : Tiling s} {o o' : Int}

namespace Shield
variable (h : Shield A B a b)
include h

theorem insert (late : s.δ+200*s.R ≤ i) (use : A.chart.insert (a+i)) :
    B.chart.insert (b+i) := by
  obtain ⟨c,hc,e⟩ := use
  unfold GSH.Sites.place at e
  rw [show c=a+(c-a) by omega] at hc
  exact ⟨b+(c-a),h.center (by omega) hc,by unfold GSH.Sites.place; omega⟩

theorem base (late : s.δ+200*s.R ≤ i) (use : A.chart.base (a+i)) :
    B.chart.base (b+i) := by
  obtain ⟨c,hc,e⟩ := use
  rw [show c=a+(c-a) by omega] at hc
  exact ⟨b+(c-a),(h.toParallel.markers (by omega)).mp hc,by omega⟩

theorem caught (late : s.δ+200*s.R ≤ i) (use : A.chart.caught (a+i)) :
    B.chart.caught (b+i) := by
  obtain ⟨c,hc,e⟩ := use
  unfold GSH.Sites.replaces at e
  rw [show c=a+(c-a) by omega] at hc
  exact ⟨b+(c-a),h.center (by omega) hc,by unfold GSH.Sites.replaces; omega⟩

theorem bits (late : s.δ+200*s.R ≤ i) (use : A.line.site (a+i)) : B.line.site (b+i) := by
  rw [A.site] at use
  rw [B.site]
  rcases use with sel|⟨mark,free⟩
  · exact Or.inl (h.insert late sel)
  · exact Or.inr ⟨h.base late mark,fun p => free (h.symm.caught late p)⟩

theorem site (late : s.δ+200*s.R ≤ i) :
    (A.line.suffix a).site i = (B.line.suffix b).site i := by
  exact Bool.eq_iff_iff.mpr ⟨h.bits late,h.symm.bits late⟩

theorem different (late : s.δ+200*s.R ≤ t) (early : (A.line.suffix a).pick t ≤ i)
    (live : i<(A.line.suffix a).bound)
    (use : (A.line.suffix a).post i)
    (missing : ¬ (B.line.suffix b).post i) : (A.line.suffix a).pick t=i := by
  have min' : min t (A.line.suffix a).bound ≤ (A.line.suffix a).pick t := (search _ _ _).lower
  have low : 140*s.R+s.δ+3*s.R ≤ i := by omega
  change A.line.post (a+i) at use
  change ¬ B.line.post (b+i) at missing
  rw [A.post] at use
  rw [B.post] at missing
  obtain ⟨c,hc,e⟩ := use
  unfold GSH.Sites.place at e
  rw [show c=a+(c-a) by omega] at hc
  have notThere : ¬ B.chart.compulsory (b+(c-a)) := by
    exact fun hb => missing ⟨_,hb,by unfold GSH.Sites.place; omega⟩
  obtain ⟨m,near,pure⟩ := h.unmatched (by omega) hc notThere
  have shift := Line.pick_suffix (P:=A.line) h.left t
  have inside : a+i < A.stop := by change i<A.stop-a at live; omega
  have pos : GSH.Sites.place s (a+(c-a)) = a+i := by unfold GSH.Sites.place; omega
  have eq : A.line.pick (a+t)=GSH.Sites.place s (a+(c-a)) :=
    A.ends.header A.signals (A.chart.designated _ hc) pure (by omega)
      (by rw [pos]; change A.line.pick (a+t) ≤ _; omega)
      (by rw [pos]; exact inside)
  omega

theorem bounds : (A.line.suffix a).bound = (B.line.suffix b).bound := by
  have := h.stop
  change A.stop-a=B.stop-b
  omega

theorem pick (late : s.δ+200*s.R ≤ t) :
    (A.line.suffix a).pick t = (B.line.suffix b).pick t := by
  unfold Line.pick
  rw [←h.bounds]
  exact search_change (fun _ lo _ => h.site (by omega))

theorem right_list (pa : A.Tiled P o) (pb : B.Tiled P o')
    (relative : o'=o+((b:Int)-a)) (late : s.δ+200*s.R ≤ t) :
    (A.line.suffix a).Right (B.line.suffix b) t := by
  refine ⟨h.bounds,fun _ lo _ => h.site (by omega),?_,
    fun _ lo => h.toParallel.theta pa pb relative (by omega),rfl⟩
  intro i early live diff
  by_cases yes : (A.line.suffix a).post i
  · exact h.different late early live yes (fun p => diff (yes.trans p.symm))
  · rw [h.pick late] at early ⊢
    rw [h.bounds] at live
    exact h.symm.different late early live (by cases z : (B.line.suffix b).post i <;> simp_all) yes

end Shield
end
end GSH.Mixed.Geom
