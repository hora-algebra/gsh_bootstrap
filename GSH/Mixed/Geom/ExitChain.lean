module

public import GSH.Mixed.Geom.Singles

@[expose] public section

/-!
An intervening chain with a following low receiver. The receiver
entrance bound is supplied by induction across all groups. The
proof retains their exact places in the full ordered run list.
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

namespace Group
variable {B Q X : Group α} {l r : List (Run α)} {q : List (Group α)}

theorem Meets.following (m : Meets K w B Q) (pos : K.runs w=l++B.run::r) :
    ∃ v, r=Q.run::v := by
  obtain ⟨u,v,ord⟩ := List.append_of_mem ((K.mem_runs w).mpr m.right.1)
  obtain ⟨u',e⟩ := m.previous ord
  rw [e,List.append_assoc,List.singleton_append] at ord
  have sorted := K.runs_sorted w
  rw [pos] at sorted
  exact ⟨v,(Run.Before.parts sorted (pos.symm.trans ord)).2⟩

theorem ends (B : Group α) (q : List (Group α)) : ∃ u, runs B q=u++[(terminal B q).run] := by
  induction q generalizing B with
  | nil => exact ⟨[],rfl⟩
  | cons Q q ih =>
    obtain ⟨u,e⟩ := ih Q
    exact ⟨B.run::u,congrArg (List.cons B.run) e⟩

namespace Sequence
variable (seq' : Sequence K w B q)
include seq'

theorem clipped (exit : Meets K w (terminal B q) Q) (left : B.x<2*g.base) :
    Chain K w B q := by
  have := exit.ages
  have := K.scales
  have := g.positive
  exact seq'.edges left (by omega)

theorem pass (exit : Meets K w (terminal B q) Q) (left : B.x<2*g.base) (many : Q.Many K)
    (ready : B.run.Ready K w p) (enter : p.out≤B.first R) :
    (K.next w p (runs B q)).out≤Q.first R := by
  have := K.scales
  have := g.positive
  induction seq' generalizing p with
  | @final B good pos =>
    rw [terminal] at exit
    have := exit.ages
    exact exit.next many (by omega) enter (exit.left.internal left exit.ages.1) ready
  | @cons B X q m pos rest ih =>
    have := m.ages
    exact ih exit (by omega) (ready.after_ready m.right.1 m.earlier)
      (m.next (rest.good.many rest.positive) (by omega) enter (m.left.internal left m.ages.1) ready)

theorem between (beginAt : Meets K w X B) (exit : Meets K w (terminal B q) Q) :
    ∃ l r, K.runs w=(l++[X.run])++runs B q++Q.run::r := by
  have := beginAt.ages
  have := K.scales
  have := g.positive
  obtain ⟨l,r,pos⟩ := (seq'.clipped exit (by omega)).located
  have start : K.runs w=l++B.run::(q.map Group.run++r) := by
    rw [pos,List.append_assoc]
    rfl
  obtain ⟨u,e⟩ := beginAt.previous start
  obtain ⟨v,last⟩ := ends B q
  have tail : K.runs w=(l++v)++(terminal B q).run::r := by
    rw [pos,last]
    simp [List.append_assoc]
  obtain ⟨z,f⟩ := exit.following tail
  exact ⟨u,z,by rw [pos,e,f]⟩

end Sequence
end Group
end
end GSH.Mixed.Geom
