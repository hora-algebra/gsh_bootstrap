module

public import GSH.Mixed.Geom.Guarded

@[expose] public section

/-!
Consecutive physical pads on one aligned template. The boundary
indices are raw, before any deletion. A zero-pad group is useful
for the low endpoint of a mixed contact.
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


structure Group (α : Type) where
  run : Run α
  x : Nat
  y : Nat
  z : Nat

namespace Group
variable (B : Group α)

def first (R : Raw α g) := B.run.pos R B.x

def last (R : Raw α g) := B.run.pos R (B.x+B.z*g.period)

def Good (K : Control R) (w : Word α) : Prop :=
  B.run.Yes R w (2*K.pre) ∧ B.run.count R=B.x+B.y+B.z*g.period

def Small (g : RawScale) := B.x+B.y<1505*g.base

def Many (K : Control R) := 45*K.C ≤ B.run.count R

def Free (K : Control R) := (K.kind (B.run.count R)).right=false

variable {B} {Q : Group α}

namespace Good
variable (h : B.Good K w)
include h

theorem first_aligned : B.run.Aligned R (B.first R) := ⟨B.x,by have := h.2;omega,rfl⟩

theorem last_aligned : B.run.Aligned R (B.last R) :=
  ⟨_,by have := h.2;omega,rfl⟩

omit h in
theorem left_length (B : Group α) (R : Raw α g) : B.first R=B.run.start R+B.x*B.run.q := rfl

theorem right_length : B.run.stop R=B.last R+B.y*B.run.q := by
  unfold Run.stop last
  rw [show B.run.count R=B.x+B.z*g.period+B.y by have := h.2;omega]
  exact B.run.pos_add R _ _

omit h in
theorem length (B : Group α) (R : Raw α g) : B.last R=B.first R+B.z*g.period*B.run.q :=
  B.run.pos_add R _ _

theorem bounds :
    B.run.lo≤B.run.start R ∧ B.run.start R≤B.first R ∧ B.first R≤B.last R ∧
    B.last R≤B.run.stop R ∧ B.run.stop R≤B.run.hi ∧ B.run.hi≤w.length := by
  have := h.1.offset
  have := g.positive
  have := K.wide
  have := h.1.inner (by omega)
  have := h.1.support.right
  have := h.first_aligned.bounds
  have := h.last_aligned.bounds
  have := length B R
  omega

theorem many (pads : 0<B.z) : B.Many K := by
  have := K.scales
  have := K.margins
  have := h.2
  have := Nat.le_mul_of_pos_left g.period pads
  unfold Many
  omega

theorem quotient (short : B.x+B.y<g.period) :
    B.run.count R/g.period=B.z ∧ B.run.count R%g.period=B.x+B.y := by
  have := K.scales
  rw [h.2,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt short,
    Nat.zero_add,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt short]
  exact ⟨rfl,rfl⟩

theorem either (short : B.x+B.y<g.period) (p : Prior) :
    (B.run.plan K w p).del K=0 ∨ (B.run.plan K w p).del K=B.z*g.period := by
  rcases (B.run.plan K w p).del_cases K with no|⟨_,d,_⟩
  · exact Or.inl no
  · right
    change _=B.run.count R/g.period*g.period at d
    rw [d,(h.quotient short).1]

theorem entry (arrives : p.out≤B.first R) : B.run.entry R p ≤ B.x :=
  h.1.entry_le.mpr arrives

theorem delete (small : B.Small g) (arrives : p.out≤B.first R) :
    (B.run.plan K w p).del K=B.z*g.period := by
  have := K.scales
  unfold Small at small
  have q := h.quotient (by omega)
  have low := K.low _ small
  have stage := K.stage_mod (B.run.count R)
  rw [q.2] at stage
  have count := h.2
  have hi := h.entry arrives
  unfold Plan.del
  change (if K.attempt (B.run.count R) ∧ B.run.entry R p+
    B.run.count R/g.period*g.period≤B.run.count R
    then B.run.count R/g.period*g.period else 0) = _
  unfold Control.attempt
  rw [q.1,stage]
  by_cases full : 1≤B.z
  · rw [ite_eq_left ⟨⟨full,low⟩,by omega⟩]
  · rw [ite_eq_right (fun a => full a.1.1),Nat.eq_zero_of_le_zero (show B.z≤0 by omega),Nat.zero_mul]

theorem before (short : B.x+B.y<g.period) (arrives : p.out≤B.first R) :
    B.run.input R p ≤ B.first R ∧ B.run.eraseEnd K w p≤B.last R := by
  have head := h.1.input_le (p:=p) (i:=B.x) arrives
  have n := h.entry arrives
  obtain e|e := h.either short p
  · refine ⟨head,Run.pos_mono ?_⟩
    change B.run.entry R p+_≤_
    rw [e];omega
  · refine ⟨head,Run.pos_mono ?_⟩
    change B.run.entry R p+_≤_
    rw [e];omega

end Good
end Group
end
end GSH.Mixed.Geom
