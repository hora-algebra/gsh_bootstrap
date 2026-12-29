module

public import GSH.Mixed.Geom.Edges

@[expose] public section

/-!
The first entering bound from §12.4. Any preceding support
blocking that entry would reach the physical seam. On an
unshifted left it would swallow the prescribed key. On a shifted
left it must equal the long incoming phase by overlap and is
instead passive and unshortened.
-/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

variable {l r : List (Run α)} {a b c : Nat} {B : Group α}

def rawKey (R : Raw α g) (w : Word α) (s : GSH.Sites.Scale) (i : Nat) :=
  GSH.Sites.Key s (fun j => line R.letter w j) i

theorem Run.Yes.no_key (yes : F.Yes R w L) (aligned : s.g=g.d+1)
    (left : F.lo≤i) (right : i+20*s.g≤F.hi) : ¬rawKey R w s i := by
  intro key
  have := yes.small
  apply key
  refine ⟨F.q,yes.positive,by omega,?_⟩
  intro j lo hi
  dsimp only
  rw [yes.support.letters _ (by omega) (by omega),yes.support.letters _ (by omega) (by omega),
    Int.natCast_add,yes.support.primitive.2.1]

namespace Group
variable {Q : Group α} (h : B.Good K w)
include h

theorem previous (pos : K.runs w=l++B.run::r)
    (cross : B.first R<(K.next w .first l).out) :
    ∃ u F, l=u++[F] ∧ F.Ready K w (K.next w .first u) ∧ F.Before B.run ∧
      B.first R<F.output K w (K.next w .first u) ∧
      F.lo+2*K.pre<B.first R+2*g.d ∧ B.first R<F.hi ∧ F.hi<B.first R+2*g.d := by
  have ne : l≠[] := by
    intro eq
    rw [eq] at cross
    change B.first R<0 at cross
    omega
  have nonempty : ∃ u F, l=u++[F] := by
    rw [←List.reverse_reverse l]
    cases h : l.reverse with
    | nil => exact (ne (by simpa using congrArg List.reverse h)).elim
    | cons f u => exact ⟨_,_,List.reverse_cons⟩
  obtain ⟨u,F,rfl⟩ := nonempty
  have sorted := K.runs_sorted w
  have valid := K.run_valid w
  rw [pos] at sorted valid
  have a := valid.split.1.split.2.ready
  have order := (List.pairwise_append.mp sorted).2.2 F (by simp) B.run (by simp)
  rw [Control.next_append] at cross
  change B.first R<F.output K w (K.next w .first u) at cross
  have := K.wide
  have := g.positive
  have := a.run.ordered h.1 (by omega) order
  have := h.bounds
  have := a.run.extent (by omega)
  have := a.early
  have := a.inner
  exact ⟨u,F,rfl,a,order,cross,by omega,by omega,by omega⟩

theorem unshifted (pos : K.runs w=l++B.run::r)
    (align : s.g=g.d+1) (key : rawKey R w s i)
    (left : B.first R+2*g.d≤i+2*K.pre)
    (right : i+20*s.g≤B.first R) : (K.next w .first l).out≤B.first R := by
  apply Nat.le_of_not_gt
  intro tooFar
  obtain ⟨_,_,_,ready,_,_,lo,hi,_⟩ := previous h pos tooFar
  exact ready.run.no_key align (by omega) (by omega) key

theorem shifted (pos : K.runs w=l++B.run::r) {G : Run α}
    (phase : G.Yes R w (2*K.pre)) (seen : B.first R≤G.hi) (long : G.lo+2*g.d≤B.first R)
    (short : G.count R<g.period) (passive : K.kind (G.count R)=.passive) :
    (K.next w .first l).out≤B.first R := by
  apply Nat.le_of_not_gt
  intro tooFar
  obtain ⟨u,F,_,ready,before,over,lo,hi,_⟩ := previous h pos tooFar
  have := K.wide
  have := g.positive
  have eq := ready.run.unique phase (by omega)
  subst G
  let prior := K.next w .first u
  have free : (K.kind (F.count R)).right=false := by rw [passive]; rfl
  have clear : (F.plan K w prior).del K=0 := Plan.del_lt short
  have endAt : F.output K w prior=F.pos R (F.short R w) := by
    rw [Run.output,ready.good.v_default free]
    unfold Plan.chosen
    rw [ite_eq_left clear]
    rfl
  have bound := ready.short_le h.1 before
  change B.first R<F.output K w prior at over
  have := h.bounds
  omega

end Group
end
end GSH.Mixed.Geom
