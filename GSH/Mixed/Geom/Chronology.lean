module

public import GSH.Mixed.Geom.Chain

@[expose] public section

/-!
Chronology at actual physical junctions. Locate the complete
chain as a contiguous run list, keeping exact prefixes, suffixes,
and previous ports. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

namespace Run.Before
variable {A B D : Run α}

theorem trans (a : A.Before B) (b : B.Before D) : A.Before D := Nat.lt_trans a b

theorem asymmetric (a : A.Before B) : ¬ B.Before A := Nat.not_lt_of_ge (Nat.le_of_lt a)

theorem irrefl (A : Run α) : ¬ A.Before A := Nat.lt_irrefl _

theorem ordered {l r : List (Run α)} (sorted : (l++D::r).Pairwise Run.Before)
    (inList : A∈l++D::r) (prior : A.Before D) : A∈l := by
  rcases List.mem_append.mp inList with h|h
  · exact h
  rcases List.mem_cons.mp h with e|later
  · subst A
    exact (irrefl _ prior).elim
  · exact (prior.asymmetric ((List.pairwise_cons.mp
      (List.pairwise_append.mp sorted).2.1).1 _ later)).elim

theorem parts {l l' r r' : List (Run α)}
    (sorted : (l++D::r).Pairwise Run.Before) (eq : l++D::r=l'++D::r') :
    l=l' ∧ r=r' := by
  rcases List.append_eq_append_iff.mp eq with ⟨u,pre,post⟩|⟨u,pre,post⟩
  · cases u with
    | nil => simp_all
    | cons y u =>
      obtain ⟨rfl,h⟩ := List.cons.inj post
      have := (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1 D
        (by rw [h];simp)
      exact (irrefl _ this).elim
  · cases u with
    | nil => simp_all
    | cons y u =>
      obtain ⟨rfl,h⟩ := List.cons.inj post
      rw [eq] at sorted
      have := (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1 D
        (by rw [h];simp)
      exact (irrefl _ this).elim

end Run.Before

namespace Group
variable {B Q : Group α} {l r : List (Run α)} {q : List (Group α)}

theorem Meets.previous (m : Meets K w B Q) (pos : K.runs w=l++Q.run::r) :
    ∃ a, l=a++[B.run] := by
  have sorted := K.runs_sorted w
  have mem := (K.mem_runs w).mpr m.left.1
  rw [pos] at sorted mem
  obtain ⟨a,b,rfl⟩ := List.append_of_mem (Run.Before.ordered sorted mem m.earlier)
  cases b with
  | nil => exact ⟨a,rfl⟩
  | cons F b =>
    have pair := List.pairwise_append.mp sorted
    have after := (List.pairwise_cons.mp (List.pairwise_append.mp pair.1).2.1).1 F (by simp)
    have before := pair.2.2 F (by simp) Q.run (by simp)
    exact (m.immediate ((K.mem_runs w).mp (by rw [pos];simp)) after before).elim

theorem Chain.located (h : Chain K w B q) :
    ∃ l r, K.runs w=l++runs B q++r := by
  induction h with
  | final a _ =>
    obtain ⟨l,r,eq⟩ := List.append_of_mem ((K.mem_runs w).mpr a.1)
    exact ⟨l,r,by simpa [runs] using eq⟩
  | @cons B Q q m _ _ _ _ ih =>
    obtain ⟨l,r,eq⟩ := ih
    rw [List.append_assoc] at eq
    change K.runs w=l++Q.run::(q.map Group.run++r) at eq
    obtain ⟨a,rfl⟩ := m.previous eq
    exact ⟨a,r,by simpa [runs] using eq⟩

end Group
end
end GSH.Mixed.Geom
