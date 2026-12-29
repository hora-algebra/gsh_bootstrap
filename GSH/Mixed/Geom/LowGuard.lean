module

public import GSH.Mixed.Geom.LowProtected

@[expose] public section

/-! Guarded small physical placements have a common whole prefix
through the displayed output and a long stretch of exposed letters
after that output, with no assumption on the continuation past demand. -/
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

open GSH.Mix.Runs GSH.Recall GSH.Mixed.Cold
variable {u v u' v' : Tape α M D g.d} {cost center source : Nat}
  {W : Almanac T R s C L D}

variable {S : Barrier} {pitch copies : Nat} {f : High.Line α}

theorem protected_side (offer : (R.layout w).Offers (.low S)) (narrow : S.bulky=false) :
    NoBulky R w S.lo (S.hi+g.G) := by
  have ext := (offer.2 narrow).1
  unfold Barrier.Exterior at ext
  refine ⟨by omega,?_⟩
  intro X mem big
  have := (offer.2 narrow).2 X mem big
  unfold Barrier.Separate at this
  omega

namespace Panel.Actual

theorem protected_low (yes : U.Actual y) (offer : (R.layout w).Offers (.low S))
    (narrow : S.bulky=false)
    (placed : R.Low w S pitch f i j copies) (lo : U.run.lo=S.lo) (hi : U.run.hi=S.hi)
    (cov : OffsetCovariant R) (east : Trial.East R (Trial.low offer placed) w')
    (text : t'=K.project ((Trial.low offer placed).apply w') T y')
    (values : SameValues K w y y' 0 (Trial.low offer placed).front) :
    Protected R t t' U.stop (Trial.reach g) ∧
    ∃ Z : Panel K ((Trial.low offer placed).apply w') T t',
      Z.Actual y' ∧ U.SamePrefix Z ∧ Protected R U.rest Z.rest 0 (Trial.reach g) := by
  have space : U.run.hi+g.G≤(Trial.low offer placed).front := by
    change U.run.hi+g.G≤Region.need g w.length (.low S)
    simp only [Region.need,narrow,Bool.false_eq_true,ite_false]
    omega
  have zone : NoBulky R w U.run.lo (U.run.hi+g.G) := by
    rw [lo,hi]
    exact protected_side offer narrow
  have held := yes.protect zone cov east.before values text space
  obtain ⟨Z,on,same⟩ := yes.again east.before values text
    (by have := g.big;omega)
  exact ⟨held,Z,on,same,same.remaining held⟩

theorem protected_hard (yes : U.Actual y) (offer : (R.layout w).Offers (.low S))
    (narrow : S.bulky=false)
    (placed : R.Low w S pitch f i j copies) (lo : U.run.lo=S.lo) (hi : U.run.hi=S.hi)
    (cov : OffsetCovariant R) (east : Trial.East R (Trial.low offer placed) w')
    (text : t'=K.project ((Trial.low offer placed).apply w') T y) :
    ∃ Z : Panel K ((Trial.low offer placed).apply w') T t',
      Z.Actual y ∧ U.SamePrefix Z ∧
      ∀ p : Tape α M D g.d, Protected R (p++U.rest) (p++Z.rest) (headAt p) (Trial.reach g) := by
  obtain ⟨_,Z,on,same,held⟩ := yes.protected_low offer narrow placed lo hi cov east text
    (fun _ _ _ _ _ => rfl)
  exact ⟨Z,on,same,fun p => by simpa only [Nat.add_zero] using held.prepend p⟩

end Panel.Actual
end
end GSH.Mixed.Geom
