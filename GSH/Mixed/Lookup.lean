module

public import GSH.Mixed.Lens

@[expose] public section

/-!
Compile a finite table of low transitions by choosing one
representative per nonempty index. The represented raw word
and the number of deleted turns need never be known by the
party that uses the transition.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold.Meter
open Geom Avoider
open scoped Classical
noncomputable section

variable {α M V I D P : Type} {g : RawScale} {R : Raw α g} {K : Geom.Control R}
variable (Y : Meter K)

abbrev Index := (Fin g.d → α) × Y.Code

theorem indices (ha : Listed α) : Listed Y.Index :=
  (arrows (Listed.fin _) ha).prod Y.codes

def index (A : Run α) (w : Word α) (p : Prior) : Y.Index :=
  (A.phase R,Y.code (A.plan K w p))

structure Sample (i : Y.Index) where
  run : Run α
  word : Word α
  prior : Prior
  ready : run.Ready K word prior
  full : 200 ≤ R.top (run.count R)
  eq : Y.index run word prior=i

variable {Y}
theorem Sample.matching {i : Y.Index} (a b : Y.Sample i) :
    Y.Match a.run a.word a.prior b.run b.word b.prior := by
  have e := a.eq.trans b.eq.symm
  exact ⟨a.ready,b.ready,a.full,b.full,congrArg Prod.fst e,
    reports a.ready.good b.ready.good (congrArg Prod.snd e)⟩

variable {q : Inquiry (Symbol α M D g.d) I V} {c : q.Reader}
  (H : Interface c P) (T : Action α M V)

def Sample.transition {i : Y.Index} (a : Y.Sample i) (z : c.Display) (u : D × P) :=
  H.walk T z (a.run.frame K a.word a.prior T u).emit

variable (Y)
def lookup (i : Y.Index) (z : c.Display) (u : D × P) : c.Display :=
  if e : Nonempty (Y.Sample i) then (Classical.choice e).transition H T z u else z

theorem lookup_correct (sat : Geom.Stable T K) {Z : Cycle c.Display}
    (lead : Z.start+6*g.d≤Y.cut) (step : Z.step ∣ Y.m)
    (z : c.Display) (u : D × P) {A : Run α} {w : Word α} {p : Prior}
    (ok : A.Ready K w p) (full : 200≤R.top (A.count R)) :
    Y.lookup H T (Y.index A w p) z u=H.walk T z (A.frame K w p T u).emit := by
  let a : Y.Sample (Y.index A w p) := ⟨A,w,p,ok,full,rfl⟩
  have instances : Nonempty (Y.Sample (Y.index A w p)) := ⟨a⟩
  rw [lookup,dite_eq_left instances]
  exact (Sample.matching (Classical.choice instances) a).transition H sat lead step z u

theorem issued (sat : Geom.Stable T K) {Z : Cycle c.Display}
    (lead : Z.start+6*g.d≤Y.cut) (step : Z.step ∣ Y.m)
    (z : c.Display) (u : D × P) (before after : Wire α M D P g.d)
    {A : Run α} {w : Word α} {p : Prior}
    (ok : A.Ready K w p) (full : 200≤R.top (A.count R)) :
    H.walk T z (before++(A.frame K w p T u).emit++after)=
      H.walk T (Y.lookup H T (Y.index A w p) (H.walk T z before) u) after := by
  rw [H.walk_append,H.walk_append,Y.lookup_correct H T sat lead step _ _ ok full]

end
end GSH.Mixed.Cold.Meter
