module

public import GSH.Mixed.Geom.PanelLetters

@[expose] public section

/-!
When the short exterior of an active raw support is unchanged,
its full terminal collar is determined by the original support.
Only gaps from the emitted output to the true natural break
need to be checked on the exterior.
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

open Tape
namespace Panel
variable (B : Panel K w T t)

/-- Local raw hypotheses on the literal exterior of the emitted
panel. The last mismatch allows an extra mark right at the end. -/
structure LiteralEnd : Prop where
  delay : B.frame.endTrim.val ≤ Tape.delay B.rest
  short : ∀ i, B.stop≤i → i<B.last → base T R.letter t i =
    (line R.letter w ((B.date:Int)+i-B.stop),none)
  next : B.run.hi<w.length → (base T R.letter t B.last).1=line R.letter w B.run.hi
  final : B.run.hi=w.length → (base T R.letter t B.last).2≠none

variable {B}
namespace LiteralEnd
variable (h : B.LiteralEnd)
include h

theorem tail (lo : B.stop≤i) (hi : i<B.last) :
    base T R.letter t i=(B.phase i,none) := by
  have := B.point
  have := B.ok.run.offset
  have := B.aligned.2.2.bounds
  rw [h.short _ lo hi,B.natural]
  unfold shift
  rw [B.ok.run.support.letters _ (by omega) (by omega)]
  congr 2
  omega

theorem last : base T R.letter t B.last ≠ (B.run.f B.run.hi,none) := by
  intro e
  by_cases more : B.run.hi<w.length
  · have := h.next more
    rw [e] at this
    exact B.ok.run.support.ends more this.symm
  · exact h.final (by have := B.ok.run.support.right; omega) (by rw [e])

end LiteralEnd

theorem LiteralEnd.natural {A : Timeline T R s C L D} {B : Panel K w T A.text}
    (literal : B.LiteralEnd) (active : B.frame.kind≠.passive) (size : L≤80*g.base) :
    NaturalEnd A B.run w B.stop B.frame.endTrim B.rest := by
  have := K.wide
  have := g.positive
  have far := (B.output.active active).before A.syntax_ok
  have := A.space.facts
  refine ⟨B.ok.run.thin (by omega),B.output.active active,literal.delay,?_,literal.last⟩
  intro i lo hi
  change B.last-100*s.R ≤ i at lo
  change i<B.last at hi
  have point : B.start+80*g.base ≤ B.stop :=
    Nat.add_le_add_left (B.ready.pure active).1 _
  have enough := B.geometry
  have eq : base T R.letter A.text i=(B.phase i,none) := by
    by_cases earlier : i<B.stop
    · have activeLong : B.start+L ≤ B.stop := Nat.le_trans (Nat.add_le_add_left size _) point
      exact B.plain (by omega) earlier
    · exact literal.tail (by omega) hi
  rw [eq,B.natural]
  unfold shift Panel.last
  congr 2
  omega

end Panel
end
end GSH.Mixed.Geom
