module

public import GSH.Mixed.Compact

@[expose] public section

/-!
Causal questions in a two-sided calculation. The answer fields
and the compiled origin labels need not agree on competing
extensions. A payment and its numerical increment do.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold.Round
open scoped Classical
noncomputable section

variable {A Q I V : Type} (D : Round A Q I V) (legal : List A → Prop)

def query : Inquiry A (Prop × Option (Stroke Q I V)) V where
  pending x y := (legal (x++y),D.answer x y)
  instant x y := if legal (x++y) then (D.answer x y).map Stroke.charge else none

/-- A local simulation of two continuations. The operands of
related are the current common episode prefix, remaining left
and right words, and their current origin labels. -/
structure Coupled where
  related : List A → List A → List A → Q → Q → Prop
  start : ∀ y z, legal y → legal z → related [] y z D.start D.start
  step : ∀ ⦃x y z i j⦄ (a : A), related x (a::y) (a::z) i j →
    let l := D.step i (x++[a]) y
    let r := D.step j (x++[a]) z
    l.charge=r.charge ∧
      ((l.fresh=none ∧ r.fresh=none ∧ related (x++[a]) y z i j) ∨
        ∃ m n, l.fresh=some m ∧ r.fresh=some n ∧ related [] y z m n)

variable {D legal}
namespace Coupled

variable (h : D.Coupled legal)
def agrees (x y z : List A) :=
  let l := D.scan x y
  let r := D.scan x z
  l.used=r.used ∧ h.related l.used y z l.entry r.entry ∧
    l.recent.map Stroke.charge=r.recent.map Stroke.charge

theorem next {x y z : List A} {a : A} (ok : h.agrees x (a::y) (a::z)) :
    h.agrees (x++[a]) y z := by
  let i := D.scan x (a::y)
  let j := D.scan x (a::z)
  have same : i.used=j.used := ok.1
  obtain ⟨cost,both⟩ := h.step a ok.2.1

  unfold agrees
  rw [D.scan_one,D.scan_one]
  rw [show D.scan x (a::y)=i by rfl,show D.scan x (a::z)=j by rfl]
  rcases both with ⟨f,g,p⟩|⟨b,c,f,g,p⟩
  · unfold i j at *
    simp only [tick,←same,f,g,Option.map_some]
    exact ⟨trivial,p,congrArg some cost⟩
  · unfold i j at *
    simp only [tick,←same,f,g,Option.map_some]
    exact ⟨trivial,p,congrArg some cost⟩

theorem compare {x y z : List A} (a : legal (x++y)) (b : legal (x++z)) :
    h.agrees x y z := by
  induction x using snoc generalizing y z with
  | nil => exact ⟨rfl,h.start _ _ a b,rfl⟩
  | append_singleton x t ih =>
    rw [List.append_assoc] at a b
    exact h.next (ih a b)

include h
theorem unique {x y z : List A} {r s : V} (a : (D.query legal).instant x y=some r)
    (b : (D.query legal).instant x z=some s) : r=s := by
  simp only [query] at a b
  split at a
  next ma =>
    split at b
    next mb => exact Option.some.inj (a.symm.trans ((h.compare ma mb).2.2.trans b))
    next => contradiction
  next => contradiction

end Coupled

theorem certified (q : Listed Q) (i : Listed I) (v : Listed V)
    (valid : Observable legal) (views : ∀ q, Bilateral (D.step q))
    (h : D.Coupled legal) : (D.query legal).Tests := by
  have rules : Bilateral (fun x y q => D.step q x y) := Bilateral.families q views
  have answers := answer_regular q i v rules
  have app := Bilateral.joined valid
  exact ⟨app.two answers Prod.mk, app.two answers
    (fun ok v => if ok then v.map Stroke.charge else none),fun _ _ _ _ _ => h.unique⟩

end
end GSH.Mixed.Cold.Round
