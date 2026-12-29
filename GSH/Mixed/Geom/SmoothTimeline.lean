module

public import GSH.Mixed.Geom.SmoothCenter

@[expose] public section

/-!
At a genuine site, equality of projected prefixes through its
previous letter settles all earlier visits, their clocks and the
tile questions specified by the two-step rule. Future signals may
vary arbitrarily, including the rightmost grid initialization.
-/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α M V D : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A B : Timeline T R s C L D}
  {x c z i p q : Nat} {P : Tiling s} {o o' : Int}

namespace Timeline.Smooth
variable (past : Tape.Smooth R.letter A.text B.text x)
include past

theorem before_marker (early : z+s.R ≤ x) : A.chart.signal z ↔ B.chart.signal z := by
  have := past.lengths
  have := A.space.room
  have := A.space.align
  apply GSH.Sites.Minima.active_eq C (s:=s) (f:=A.observed) (h:=B.observed) (z:=z) (L:=(Tape.letters A.text).length+1)
    (R:=(Tape.letters B.text).length+1) (by omega) (by omega)
  exact fun j hj => past.observed T (by omega)

theorem site_history (live : x<A.stop) (other : x<B.stop)
    (a : A.Tiled P o) (b : B.Tiled P o') :
    GSH.Sites.PastData A.chart B.chart x := by
  refine ⟨live,other,fun _ hz => before_marker past hz,?_,?_,?_⟩
  · intro c hc
    exact ⟨past.center A.syntax_ok B.syntax_ok A.space T hc,
      past.symm.center B.syntax_ok A.syntax_ok B.space T hc⟩
  · intro c hc
    exact ⟨past.compulsory A.syntax_ok B.syntax_ok A.space T hc,
      past.symm.compulsory B.syntax_ok A.syntax_ok B.space T hc⟩
  · intro z lo hit j early
    exact a.past b z hit (fun i hi => before_marker past (by omega)) j early

variable (live : x<A.stop) (other : x<B.stop)
  (a : A.Tiled P o) (b : B.Tiled P o') (now : A.line.site x)
include live other a b now

theorem current : B.line.site x := by
  have eq := (site_history past live other a b).same (Nat.le_refl x)
  exact eq.symm.trans now

theorem exposed : A.line.Exposed B.line x :=
  (site_history past live other a b).exposed A.ends A.signals ((A.site x).mp now)

theorem cost_eq (h : i≤x) : A.cost i = B.cost i := by
  have ex := exposed past live other a b now
  have facts : ∀ j, j≤x → A.line.clock s.δ x + B.line.clock s.δ j =
      B.line.clock s.δ x + A.line.clock s.δ j :=
    fun _ order => A.line.causal _ order live other now (fun _ _ => ex.same _)
  have xeq := facts _ (Nat.zero_le _)
  rw [Line.clock_zero,Line.clock_zero] at xeq
  have := facts i h
  unfold cost
  omega

omit other in
theorem settled_grid (early : p+s.δ+299*s.R≤x) (region : i ≤ p+294*s.R) :
    P.grid o A.marks i = P.grid o' B.marks i := by
  obtain ⟨z,marker,lo,hi⟩ := A.witness now live
  have := s.enough
  exact a.past_grid b z marker (fun k hk => before_marker past (by omega)) i (by omega)

omit now in
theorem instruction (old : A.line.site p) (next : A.line.next p = x)
    (trial : GSH.Sites.Trial s A.observed A.stop p q) :
    q+100*s.g ≤ x ∧
    (∀ i : Nat, i ≤ p+100000000*s.R → P.grid o A.marks i = P.grid o' B.marks i) ∧
    ((∀ i : Nat, i ≤ q+100000000*s.R → P.grid o A.marks i = P.grid o' B.marks i) ∨
      ∃ c, A.chart.compulsory c ∧ B.chart.compulsory c ∧ A.ends.br c=q ∧
        GSH.Sites.place s c=x) := by
  have inside : A.chart.line.next p < A.chart.stop := by
    change A.line.next p < A.stop
    omega
  have h : GSH.Sites.Known A.ends p q x := by
    rw [←next]
    exact A.ends.next_ok A.signals A.space.large ((A.site _).mp old) inside trial
  obtain ⟨z,marker,lo,near,times⟩ := h.anchor
  have move : ∀ i : Nat, i+s.R ≤ z → P.grid o A.marks i = P.grid o' B.marks i :=
    fun i hit => a.past_grid b z marker (fun j hj => before_marker past (by omega)) i hit
  unfold GSH.Sites.settledTo at near
  refine ⟨h.through,fun i hi => move i (by omega),?_⟩
  rcases times with enough | ⟨c,k,seen,eq,site⟩
  · unfold GSH.Sites.settledTo at enough
    exact Or.inl (fun j hj => move j (by omega))
  · exact Or.inr ⟨c,k,((site_history past live other a b).choice c seen).mp k,eq,site⟩

end Timeline.Smooth
end
end GSH.Mixed.Geom
