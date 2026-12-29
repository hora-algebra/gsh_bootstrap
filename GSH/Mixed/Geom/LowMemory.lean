module

public import GSH.Mixed.Geom.MemoryPanel

@[expose] public section

/-! Inward-facing low suffixes. The receiver keeps a complete
ordered output, even on a bulky support whose only guard is the
literal preview after its terminal failure. -/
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


def NoBulky (R : Raw α g) (w : Word α) (a b : Nat) :=
  b≤w.length ∧ ∀ X, X∈(R.layout w).barriers → X.bulky → X.hi≤a ∨ b≤X.lo

namespace NoBulky
variable (h : NoBulky R w a b)
include h

theorem bare : Bare R w a b (4000*g.base) := Trial.bare h.2

theorem zero (lo : U.run.lo<b) (hi : a<U.run.hi) : U.erased=0 := by
  have small : R.top (U.run.count R)<1000 := by
    apply Nat.lt_of_not_ge
    intro large
    let X : Barrier := ⟨true,U.run.lo,U.run.hi⟩
    have mem := (R.mem w X).mpr ⟨U.run.q,U.run.f,U.ok.run.support,Nat.le_trans (by decide) large,
      ⟨fun _ => large,fun _ => rfl⟩,by simp [X]⟩
    rcases h.2 _ mem rfl with l|r
    · exact Nat.not_le_of_gt hi l
    exact Nat.not_le_of_gt lo r
  have := Nat.mul_le_mul_right g.base (show R.top (U.run.count R)+2≤1002 by omega)
  have := R.upper (U.run.count R)
  have := K.scales
  exact Plan.del_lt (show U.run.count R<g.period by omega)

theorem read (text : t=K.project w T y) (lo : a≤x) (hi : x<b) : K.Read w t x := by
  rcases Control.progress text (Nat.lt_of_lt_of_le hi h.1) with e|⟨B,_,l,r⟩
  · exact e
  have := B.enter
  have := B.ok.run.offset
  have adv := B.advance
  have date : B.edge≤B.date := B.ok.early.2.2.1
  have := B.leave
  have := B.ok.inner
  rw [h.zero (U:=B) (by omega) (by omega),Nat.zero_mul] at adv
  omega

theorem straight (text : t=K.project w T y) : Straight K w a b := by
  refine ⟨h.1,?_⟩
  intro i first last
  induction first with
  | refl => rfl
  | @step j le ih =>
    rw [(h.read text le last).1]
    have := ih (by omega)
    omega

end NoBulky

variable {arm : Trial.Cut α} {V₀ : Panel K arm.word T t}
    {tail : Word α}

theorem Panel.Actual.replay (yes : V₀.Actual y)
    (demand : min arm.word.length (V₀.run.hi+g.base)≤arm.front)
    (east : Trial.East R arm tail)
    (text : t'=K.project (arm.apply tail) T y') (values : SameValues K arm.word y y' 0 arm.front)
    (atEnd : arm.apply tail=arm.word → y=y') :
    ∃ U' : Panel K (arm.apply tail) T t', U'.Actual y' ∧ V₀.SamePrefix U' := by
  by_cases room : V₀.run.hi+g.base≤arm.front
  · exact yes.again east.before values text room
  have eq : arm.apply tail=arm.word := by
    rcases east with eq|⟨_,_,_,_⟩
    · exact eq
    omega
  have same := atEnd eq
  subst y'
  have old : t=K.project arm.word T y := by obtain ⟨_,_,a⟩ := yes;exact a.project
  rw [eq,←old] at text
  subst t'
  rw [eq]
  exact ⟨V₀,yes,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Panel.Actual.original (yes : V₀.Actual y)
    (trial : Trial.Division K arm B) (same : V₀.run=B.run)
    (east : Trial.East R arm tail)
    (text : t'=K.project (arm.apply tail) T y) :
    ∃ U' : Panel K (arm.apply tail) T t', U'.Actual y ∧ V₀.SamePrefix U' :=
  yes.replay (by rw [same];exact trial.demand) east text
    (fun _ _ _ _ _ => rfl) (fun _ => rfl)

end
end GSH.Mixed.Geom
