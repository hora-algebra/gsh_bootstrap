module

public import GSH.Pinning.Reserve

@[expose] public section

/-!
Passive offers. First choose a calibrated guard and all
projected data. Every chosen fine remainder and every copy is
still available. A requested late certificate is retained and
the offset is exactly the prescribed guard plus remainder.
-/
set_option autoImplicit false
namespace GSH.Pinning.Assembly
open Scaled Physical Stages FineSignal Coarse
variable {E A : Type} {n k : Nat} {τ : Int} {P : Config E n τ}
    {B : Assembly P A k} {z : Int} {r : Role n} {j : P.J} {b : P.B} {u : Int}
    {D : B.Draft z r j b u}

namespace Request
variable (R : Request D)

def Issued (i : Fin P.copies) (t : B.F.Tag) (x y : Int) :=
  B.F.Offer t x y z r R.e R.tail ∧
  B.G.copy t.1.1 t.1.2=i ∧
  (B.recd t.1).parameter=b ∧
  (∀ f, r=.ordinary f → f.late=true → B.F.cert t=R.word) ∧
  (r≠.inner → B.fixed t.1=D.value) ∧ (B.recd t.1).spare=R.spare ∧ B.Chosen t.1 R.keys ∧ B.pre t.1=u%P.Φ ∧ B.sent t.1 z

theorem issue {i : Fin P.copies} {p : P.Y.Plan P.d} {x y : B.W.P.Arm}
    (g : B.W.P.Real x y z) (h : R.names x.t p i) (a : B.W.answer.valid x.t)
    (q : B.W.Positioned x) :
    R.Issued i (tag x) (B.W.P.physical x) (B.W.P.physical y) := by
  have offer := Wiring.offer g a q
  change B.F.Offer _ _ _ z (B.typeOf x.t) (B.recd x.t).payload (B.recd x.t).tail at offer
  rw [h.1,h.2.1] at offer
  refine ⟨offer,h.2.2.2.1,?_,h.2.2.2.2.1,h.2.2.1,?_,h.2.2.2.2.2.1,(R.named h).2.2.2.1,h.2.2.2.2.2.2⟩
  · change (B.recd x.t).parameter=_
    rw [h.2.1];rfl
  · change (B.recd x.t).spare=_
    rw [h.2.1];rfl

theorem issue_distinct {i i' : Fin P.copies} {t t' : B.F.Tag} {x y x' y' : Int}
    (h : R.Issued i t x y) (g : R.Issued i' t' x' y') (e : t.1=t'.1) : i=i' := by
  rw [←h.2.1,←g.2.1,e]

theorem passive {α : Int} (d : Digit P.D α) (i : Fin P.copies) :
    ∃ t x y, R.Issued i t x y ∧
      (B.recd t.1).plan=.inr (P.Y.index d,P.Y.index (Ordinary.rem P.pos z)) ∧
      B.Aphase t.1=α ∧
      (∀ f, r=.ordinary f → f.late=true → B.F.offset t=α+P.D*D.value) := by
  let p : P.Y.Plan P.d := .inr (P.Y.index d,P.Y.index (Ordinary.rem P.pos z))
  obtain ⟨q⟩ := R.reserve p i
  have h : (B.recd q.t).plan=p := by rw [q.fields.2.1];rfl
  have real := Coupling.createPassive (P:=B.W.P) q.left q.right d q.sum (R.extension q.fields) h
  let x : B.W.P.Arm := ⟨q.t,none,q.g,q.a,α⟩
  let y : B.W.P.Arm := ⟨q.t,none,q.h,q.b',z%P.D-α⟩
  have cert : B.W.P.Real x y z := real
  have valid : B.W.answer.valid x.t := by
    intro _ _ _ e
    change (B.recd q.t).plan=.inl _ at e
    rw [h] at e
    contradiction
  have close : ∀ f, r=.ordinary f → f.late=true → B.offset q.t=α+P.D*D.value := by
    intro f a lf
    have ne : r≠.inner := by simp [a]
    rw [offset,q.fields.1.trans a,h,q.fields.2.2.1 ne]
    simp only [p,lf,ite_true,P.Y.indexed d]
  have pos : B.W.Positioned x := by
    intro f e
    have eq : B.typeOf q.t=.ordinary f := e
    have rr : r=.ordinary f := q.fields.1.symm.trans eq
    constructor
    · intro lf
      change B.offset q.t=0
      rw [offset,eq,h]
      simp only [p,lf,Bool.false_eq_true,ite_false]
    · intro lf
      have g := (guardLeft (B.lowL q.left.1)).1
      have ne : r≠.inner := by simp [rr]
      have neq : q.t.1≠inner n :=
        fun v => ne (q.fields.1.symm.trans ((B.is_inner q.t).mp v))
      have fixed := (B.locked q.left.1 neq).trans (q.fields.2.2.1 ne)
      refine ⟨g.1,?_⟩
      change B.offset q.t=α+P.D*q.g
      rw [close f rr lf,fixed]
  refine ⟨_,_,_,R.issue cert q.fields valid pos,h,?_,close⟩
  change B.Aphase q.t=α
  rw [Aphase,h]
  exact P.Y.indexed _

end Request
end GSH.Pinning.Assembly

