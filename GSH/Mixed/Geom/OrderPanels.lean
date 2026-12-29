module

public import GSH.Mixed.Geom.Trace

@[expose] public section

/-! Raw and projected ordering, including zero-width panels. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}


variable {l r l' r' : List (Run α)} {y : Run α → Prior → D}
namespace Panel
variable {B Q : Panel K w T t}

theorem ext (e : B.run=Q.run) (p : B.prior=Q.prior) (d : B.data=Q.data)
    (l : B.left=Q.left) (r : B.rest=Q.rest) : B=Q := by
  cases B;cases Q
  cases e;cases p;cases d;cases l;cases r
  rfl

theorem At.unique (h : B.At y l r) (k : Q.At y l r) (run : B.run=Q.run) : B=Q := by
  have prior := h.fromPrior.trans k.fromPrior.symm
  exact ext run prior (by rw [h.recorded,k.recorded,run,prior])
    (by rw [h.preceding,k.preceding,run]) (by rw [h.following,k.following,run,prior])

theorem At.split_order {z' : List (Run α)} (h : B.At y l r) (k : Q.At y l' r')
    (eq : l'=l++B.run::z') : B.date≤Q.first := by
  have past : (K.next w .first l').out≤Q.first := by
    rw [←k.fromPrior]
    exact Q.ok.early.1
  rw [eq,K.next_append,←h.fromPrior] at past
  have valid := k.before
  rw [eq] at valid
  have z := valid.split.2.rest.increasing
  rw [←h.fromPrior] at z
  exact Nat.le_trans z past

theorem Actual.order (h : B.Actual y) (k : Q.Actual y) :
    B=Q ∨ B.date≤Q.first ∨ Q.date≤B.first := by
  obtain ⟨l,r,h⟩ := h
  obtain ⟨l',r',k⟩ := k
  have eq := h.split.symm.trans k.split
  rcases List.append_eq_append_iff.mp eq with ⟨u,pre,post⟩|⟨u,pre,post⟩
  · cases u with
    | nil =>
      simp only [List.append_nil] at pre
      obtain ⟨e,rfl⟩ := List.cons.inj post
      subst l'
      exact Or.inl (h.unique k e)
    | cons f u =>
      obtain ⟨rfl,h'⟩ := List.cons.inj post
      exact Or.inr (Or.inl (h.split_order k pre))
  · cases u with
    | nil =>
      simp only [List.append_nil] at pre
      obtain ⟨e,rfl⟩ := List.cons.inj post
      subst l'
      exact Or.inl (h.unique k e.symm)
    | cons f u =>
      obtain ⟨rfl,h'⟩ := List.cons.inj post
      exact Or.inr (Or.inr (k.split_order h pre))

theorem Actual.coords (h : B.Actual y) :
    K.coord w B.first=B.start ∧ K.coord w B.edge=B.start ∧ K.coord w B.date=B.stop := by
  obtain ⟨_,_,h⟩ := h
  exact h.coords

theorem Actual.projected (h : B.Actual y) (k : Q.Actual y) :
    B=Q ∨ B.stop≤Q.start ∨ Q.stop≤B.start := by
  have := h.coords
  have := k.coords
  rcases h.order k with e|first|last
  · exact Or.inl e
  · have := K.coord_mono w first
    omega
  · have := K.coord_mono w last
    omega

theorem Actual.common (h : B.Actual y) (k : Q.Actual y)
    (a : B.start≤i) (b : i<B.stop) (c : Q.start≤i) (d : i<Q.stop) : B=Q := by
  rcases h.projected k with e|a|a
  · exact e
  · omega
  · omega

end Panel
end
end GSH.Mixed.Geom
