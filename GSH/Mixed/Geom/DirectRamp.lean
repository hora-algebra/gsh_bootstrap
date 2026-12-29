module

public import GSH.Mixed.Geom.Handoff

@[expose] public section

/-! An immediate onset needs no record of preceding active
supports. Their end gaps already bound their slots. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}
open Tape
open GSH.Recall
variable {f f' : Frame α M D g.d} {u' v' : Tape α M D g.d} {r a b c n : Nat}

theorem Installed.before_now (h : Installed A u f v)
    (active : Active A.text i) (early : i<endAt u f) : i≤headAt u :=
  Nat.le_of_not_gt (fun inside => before_end h.text inside early active)

theorem Installed.direct (h : Installed A u f v)
    (site : A.line.site j) (live : j<A.stop) (reach : j≤endAt u f)
    (near : headAt u≤j+200*s.R) : Ramp A j u f v := by
  refine ⟨h,site,live,reach,?_,Or.inl near⟩
  intro i active early
  have := h.before_now active early
  have := A.space.large
  omega

theorem Approach.pure (c : Nat) (tiny : n≤s.R) (overlap : i≤c)
    (periodic : GSH.Sites.Low s A.observed (j+200*s.R) (c-n)) : Approach A j i :=
  Or.inr ⟨_,_,Nat.le_refl _,by omega,periodic⟩

end
end GSH.Mixed.Geom
