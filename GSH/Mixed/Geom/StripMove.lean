module

public import GSH.Mixed.Geom.StripFree

@[expose] public section

/-! A marked gap on the translated shift still gives a
real first failed letter of the sending periodic word. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t : Tape α M D g.d} {F : Run α} {p : Prior}
  {i j x z a b c n n₂ d k r len q : Nat}
  {y : Run α → Prior → D} {P : Pins K}
  {W : Cold.Almanac T R s C L D} {step : Int}

open Tape GSH.Mix.Runs


theorem first_mark (order : i≤r) (mark : (observed T R t r).2≠none) :
    ∃ j, i≤j ∧ j≤r ∧ Strip.MarkedAt T R t i j := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases has : ∃ j, i≤j ∧ j<r ∧ (observed T R t j).2≠none
    · obtain ⟨j,lo,hi,m⟩ := has
      obtain ⟨z,l,h,v⟩ := ih j hi lo m
      exact ⟨z,l,by omega,v⟩
    exact ⟨r,order,Nat.le_refl _,mark,fun x l h =>
      Classical.byContradiction (fun neg => has ⟨x,l,h,neg⟩)⟩

namespace HighOrigin
variable (h : HighOrigin P w y A n a b n₂ i)
include h

theorem arrival_size : K.coord w b≤headAt A.text := by
  have live := h.high.live
  have length := h.length
  have := K.coord_mono w live
  rw [Control.coord_last h.text] at this
  omega

theorem shifted_departure (present : Strip.MarkedAt T R A.text i r)
    (before : r≤K.coord w b) (far : i+d+F.q≤r) (motion : Shifted P w a F)
    (onset : F.lo+K.coord w b≤i+d+a) :
    Survey.Departure T R A.text i d F.q r := by
  have := h.arrival_size
  have := motion.support.positive
  have clear := present.2.inside (Nat.le_add_right i d) (Nat.le_refl _)
  refine ⟨far,clear,?_,?_,by omega⟩
  · have view := h.high.view h.text
    have := h.start
    have := motion.live
    have read (j : Nat) (l : i+d≤j) (m : j<r) :
        observed T R A.text j=(atGap F a (K.coord w b) j,none) := by
      apply Prod.ext
      · let x := j+a-K.coord w b
        have bounds : n≤x ∧ x<a ∧ j+a=K.coord w b+x ∧ F.lo≤x := by unfold x;omega
        change (signal T R.letter A.text j).1=_
        rw [signal_label,view _ _ bounds.1 bounds.2.1 bounds.2.2.1,
          motion.support.support.letters _ (by omega) (by omega)]
        unfold atGap shift
        change _=F.f _
        congr 1
        omega
      exact clear j l m
    intro j l m
    rw [read _ (by omega) m,read _ l (by omega),Int.natCast_add,atGap,
      (shifted_least motion.support.support.primitive ((a:Int)-K.coord w b)).2.1]
  intro eq
  apply present.1
  rw [eq]
  exact clear _ (by omega) (by omega)

end HighOrigin
end
end GSH.Mixed.Geom
