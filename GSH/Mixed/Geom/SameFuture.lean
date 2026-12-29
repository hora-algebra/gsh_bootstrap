module

public import GSH.Mixed.Geom.LitSuffix

@[expose] public section

/-! Equality of the entire far tape, and of all observed
symbols strictly following the physical contact. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

open Tape
variable {l m r : List (Run α)} {y : Run α → Prior → D}
  {U Z : Panel K w T t} {a b c n n₂ : Nat}
  {B Q X : Group α} {q : List (Group α)}

variable {G H : Run α} {d k : Nat} {w' w'' : Word α} {y' : Run α → Prior → D}
variable {P : Pins K} {e : Nat} {l' r' : List (Run α)}

variable {p' : Prior} {F' G' : Run α} {t' : Tape α M D g.d}
  {A' : Timeline T R s C L D} {U' : Panel K w' T t'} {z' : Nat}

namespace TwinSuffix
variable (h : TwinSuffix T K w w' a b y y' t t')
include h


theorem join_at (act : U.Actual y) (lo : a<U.run.lo)
    (near : U.run.lo≤a+inward g) :
    ∃ i, i+20*g.d≤shelter g ∧ Together t t' (K.coord w a) (K.coord w' b) i := by
  obtain ⟨Y,there,f⟩ := h.match_panel lo
  have size := (h.left.bank.narrow U.ok.run lo near).2
  have := U.ok.port_trims
  have := U.ok.run.offset
  have date : a≤U.date ∧ U.date≤U.run.hi := by
    have := U.ok.inner
    have := U.ok.early
    unfold Panel.date
    omega
  have := (h.opposite.result f act there).1
  have left : U.stop=K.coord w a+(U.date-a) := by
    rw [←act.coords.2.2,←h.left.fix (by omega),Nat.add_sub_of_le date.1]
  have right : Y.stop=K.coord w' b+(U.date-a) := by
    rw [←there.coords.2.2,←h.right.fix (by omega),show b+(U.date-a)=Y.date by omega]
  have last := Y.text
  rw [←h.opposite.rest f act there h.data] at last
  exact ⟨_,by omega,_,_,_,U.text,last,U.prefix_size.trans left,Y.prefix_size.trans right⟩

theorem together :
    ∃ i, i+20*g.d≤shelter g ∧ Together t t' (K.coord w a) (K.coord w' b) i := by
  by_cases far : Remote K w a
  · obtain ⟨l,r,z,e,f,x,y⟩ := h.opposite.remote far h.left.text h.right.text h.data
    have := allowances g
    exact ⟨curb g,by omega,l,r,z,e,f,x.trans (h.left.fix (by omega)),
      y.trans (h.right.fix (by omega))⟩
  unfold Remote at far
  obtain ⟨F,bad⟩ := Classical.not_forall.mp far
  have both := Classical.not_imp.mp bad
  have early := Classical.not_imp.mp both.2
  obtain ⟨U,act,exactRun⟩ := Panel.at_run h.left.text both.1
  exact h.join_at act (by rw [exactRun];exact early.1)
    (by rw [exactRun];exact Nat.le_of_not_gt early.2)

theorem lengths : headAt t+K.coord w' b=headAt t'+K.coord w a := by
  obtain ⟨_,_,same⟩ := h.together
  exact same.lengths.2.2

theorem observed (lo : 0<i) :
    Tape.observed T R t (K.coord w a+i)=Tape.observed T R t' (K.coord w' b+i) := by
  obtain ⟨k,short,same⟩ := h.together
  by_cases far : k+3*g.d<i
  · exact same.signal T R.letter far
  rw [h.left.read lo (by omega),h.right.read lo (by omega),
    h.slide.letter (i:=(a+i:Nat)) (j:=(b+i:Nat)) (by omega) (by omega)]

end TwinSuffix
end
end GSH.Mixed.Geom
