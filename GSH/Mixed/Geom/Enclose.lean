module

public import GSH.Mixed.Geom.Lift
public import GSH.Mixed.Geom.Saturate

@[expose] public section

/-! Locating an unmarked small-period interval in a single
actual support, with both nominal endpoint estimates. -/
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
variable {a b n q : Nat} {f : Line α} {B Q : Panel K w T t}
  {y : Run α → Prior → D}

namespace Panel

theorem Actual.enclose (h : B.Actual y) (l : B.run.lo≤x) (r : z≤B.run.hi) :
    B.start≤K.coord w x+4*g.d ∧ K.coord w z≤B.stop+4*g.d := by
  have := B.enter
  have := B.leave
  have := B.ok.run.offset
  have := B.ok.inner
  have := B.ok.run.small
  have := B.frame.startTrim.isLt
  have := B.frame.endTrim.isLt
  have := h.coords
  constructor
  · rcases Nat.le_total x B.first with k|k <;> have := K.coord_mono w k <;> omega
  · rcases Nat.le_total z B.date with k|k <;> have := K.coord_mono w k <;> omega

structure Covers (B : Panel K w T t) (a b q : Nat) (f : Line α) : Prop where
  period : B.run.q=q
  phase : B.phase=f
  left : B.start≤a+10*g.d
  right : b≤B.stop+10*g.d

namespace Covers
variable (h : B.Covers a b q f)
include h

theorem unique (actual : B.Actual y) (other : Q.Actual y)
    (k : Q.Covers a b q f) (room : a+20*g.d<b) : B=Q := by
  have := h.left
  have := h.right
  have := k.left
  have := k.right
  exact actual.common (i:=a+10*g.d) other (by omega) (by omega) (by omega) (by omega)

theorem inside (l : a+10*g.d≤i) (r : i+10*g.d<b) :
    line R.letter (letters t) i=f i := by
  have := h.left
  have := h.right
  rw [B.literal (by omega) (by omega),h.phase]

theorem right_break (room : a+10*g.d<b) (stop : observed T R t b≠(f b,none)) :
    B.stop≤b ∧ B.nominalStop≤b+20*g.d ∧ b≤B.nominalStop+20*g.d := by
  have := h.left
  have := h.right
  have := B.geometry
  by_cases early : b<B.stop
  · have e := B.pure (i:=b) (by omega) early
    rw [h.phase] at e
    exact (stop e).elim
  omega

theorem left_break (room : a+10*g.d<b)
    (start : 0<a → observed T R t (a-1)≠(f (a-1:Nat),none)) :
    a≤B.start+1 ∧ B.nominalStart≤(a:Int)+20*g.d ∧ (a:Int)≤B.nominalStart+20*g.d := by
  have := h.left
  have := h.right
  have := B.geometry
  by_cases late : B.start+1<a
  · have e := B.pure (i:=a-1) (by omega) (by omega)
    rw [h.phase] at e
    exact (start (by omega) e).elim
  have := g.positive
  omega

end Covers
end Panel

theorem CleanRun.enclose (h : CleanRun T R t a b q f)
    (small : q≤K.Q₀) (text : t=K.project w T y)
    (room : a+4*K.pre≤b) :
    ∃ B : Panel K w T t, B.Actual y ∧ B.Covers a b q f := by
  have := K.wide
  have := g.positive
  obtain ⟨x,z,_,sz,cx,cz,size,agree⟩ := h.restore_span small text
    (i:=a+3*g.d) (j:=b-3*g.d) (by omega) (by omega) (by omega)
  obtain ⟨F,l,r,_,_,ok⟩ := Run.large_interval (L:=2*K.pre) (by omega) sz h.small
    (shifted_least h.least _) agree
  obtain ⟨B,k,rfl⟩ := Panel.at_run text ok
  have := k.enclose l r
  have := h.small
  have := B.ok.run.small
  obtain ⟨period,phase⟩ := h.sees (B:=B) (by omega)
  exact ⟨B,k,period,phase,by omega,by omega⟩

end
end GSH.Mixed.Geom
