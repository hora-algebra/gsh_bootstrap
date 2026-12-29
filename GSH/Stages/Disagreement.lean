module

public import GSH.Stages.Verification

@[expose] public section

/-!
All disagreements are read correctly. Within a single stage the later
readers see distinct concrete earlier tag addresses, irrespective of the
choice of bin. Across stages, every stage reader must return none.
-/

set_option autoImplicit false
namespace GSH.Stages.Tower
variable {s k c : Nat} {δ : Int} {E : Fin s → Type} {D : Demand s}
    {a : Tower E D δ k c} {t u : a.T} {x y z : a.X} {i : Fin s}

theorem same_stage {v w : (a.p i).T} (n : v≠w)
    (g : a.L ⟨i,v⟩ x) (r : a.R ⟨i,w⟩ y) (err : a.Near x y z) :
    a.result z i=some (a.label ⟨i,v⟩,a.label ⟨i,w⟩) := by
  obtain ⟨x',g',c⟩ := r.2.2.2
  have off := err.at_active g g' i rfl
  rw [role,ite_eq_left rfl,c.1] at off
  have loc : (a.Z i).book.near δ ((a.Z i).box.coord (a.point i z))
      ((a.Z i).box.coord ((a.stage i).ext w)) := by
    intro j
    have h := off j
    simp only [Mix.External.Book.blank,Int.add_zero] at h
    exact h
  have k := (a.stage i).active n g.1 r.1 loc (z:=block z i) (fun j => err ⟨_,j⟩)
  rw [result,k]
  rfl

theorem cross (n : t≠u) (g : a.L t x) (r : a.R u y) (err : a.Near x y z) :
    a.read z=some (a.label t,a.label u) := by
  by_cases e : t.1=u.1
  · have hit : a.result z t.1=some (a.label t,a.label u) := by
      rcases t with ⟨i,v⟩
      rcases u with ⟨j,w⟩
      change i=j at e
      subst j
      exact same_stage (fun eq => n (congrArg (Sigma.mk i) eq)) g r err
    have last : Latest (a.result z) t.1 := by
      refine ⟨by rw [hit]; simp,?_⟩
      intro j h
      have p : u.1<j := by rw [←e];exact h
      exact silent g r err (by omega) (by omega) (earlier (Ne.symm n) p)
    exact (top _ last).trans hit
  · have nil (j : Fin s) : a.result z j=none := by
      by_cases f : j=t.1
      · subst j; exact distinct_left g r err e
      by_cases h : j=u.1
      · subst j; exact distinct_right g r err e
      exact silent g r err h f (different (Ne.symm e) _)
    have near := total_close err
    rw [total_left g] at near
    have diff : a.label t≠a.label u := fun v => e (congrArg
      (fun p : Alphabet E k => p.1) v)
    rw [read,bottom _ nil]
    exact Cyclic.read_cross a.h.cyc diff g.2.1 r.2.1 near

end GSH.Stages.Tower
