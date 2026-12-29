module

public import GSH.GuardScale.Faithful

@[expose] public section

/-!
Actual forcing statements, with no hypotheses on labels
beyond their individual angular tests. The geometry supplies
the scalar shifts and tells which earlier roles are possible.
-/
set_option autoImplicit false
namespace GSH.GuardScale
noncomputable section
open Classical GuardBook Pack Pinning
variable {A P R E L : Type} {w : Schema A P R} {n k : Nat} {τ : Int}
    {G : Config E n τ} {B : Assembly G L k}

namespace Binding
variable (H : Binding G w) (B : Assembly G L k)
    {x y z α β a b : Int} {t : B.T}
variable {u v : B.W.P.Arm} {l r l' r' : Field B A P R}
variable {q q' : B.F.Tag}

variable {q₀ : B.F.Tag} {A₀ : A} {p : P} {m : R}
    {d d' : Int} {b₀ : Field B A P R}

def unshifted (B : Assembly G L k) (q : B.F.Tag) :=
  (B.F.info q).1=.inner ∨ (B.F.info q).1=.outer

def Z (b : Field B A P R) (d : Int) := valSum b ((H.W B).digits d)
def mixed (z d : Int) := valSum ((H.W B).digits z) ((H.W B).digits d)
def seen (z d : Int) (l : Field B A P R) := diff (H.mixed B z d) l

def foreignOK (q' : B.F.Tag) (A₀ : A) (r : Field B A P R) (d' : Int) :=
  ∀ j, (H.key B q'.1).index=some j →
    ¬Addresses.reject w.step w.r₂ (panel (H.Z B r d') A₀) j

def phaseOK (A₀ : A) (p : P) (r : Field B A P R) (d' : Int) :=
  ¬Near w.b (H.Z B r d' (.check A₀ p)) 0 w.r₂

variable {B H}

theorem true_foreign (l₀ : H.West B q₀ x b₀) (r₀ : H.East B q' y r)
    (e : ¬(H.key B q'.1).native A₀)
    (near : Near B.F.N (x+y) (z+d) (300*(H.W B).stride)) :
    Foreign w.toScale A₀ (H.seen B z d b₀) (H.out B q'.1) := by
  rw [←H.output]
  exact foreign_ok ((H.W B).terminal l₀.summand r₀.summand near) r₀.key e

theorem true_native (l₀ : H.West B q₀ x b₀) (r₀ : H.East B q' y r)
    (e : (H.key B q'.1).native A₀)
    (other : ¬(H.key B q'.1).atPhase A₀ p)
    (near : Near B.F.N (x+y) (z+d) (300*(H.W B).stride)) :
    Native w.toScale A₀ p (H.seen B z d b₀) :=
  native_ok ((H.W B).terminal l₀.summand r₀.summand near) r₀.key e other

theorem deep_native (l₀ : H.West B q₀ x b₀) (r₀ : H.East B q' y r)
    (e : (H.key B q'.1).native A₀)
    (near : Near B.F.N (x+y) (z+d) (300*(H.W B).stride)) :
    ¬Foreign w.toScale A₀ (H.seen B z d b₀) m :=
  native_only ((H.W B).terminal l₀.summand r₀.summand near) r₀.key e _

theorem extra_name (e : unshifted B q') (H : Binding G w) :
    ∃ j, (H.key B q'.1).index=some j := by
  rcases e with k|k
  · exact ⟨_,H.address B k⟩
  · exact ⟨_,H.external B k⟩

theorem conflict (l₀ : H.West B q₀ a b₀) (next : (B.F.info q₀).1=.positive)
    (lamp : (H.key B q₀.1).native A₀)
    (earlier : B.F.L q x) (Rhs : B.F.R q' y)
    (ok : (B.F.info q).1≠.outer)
    (u : H.West B q x l) (v : H.East B q' y r)
    (unshift : unshifted B q') (test : H.foreignOK B q' A₀ r d')
    (near : Near B.F.N (x+y) z (300*(H.W B).stride))
    (change : Near B.F.N d d' (300*(H.W B).stride))
    (hit : Foreign w.toScale A₀ (H.seen B z d b₀) m) :
    q=q' := by
  obtain ⟨j,eq⟩ := extra_name unshift H
  have real := (H.W B).earlier u.summand v.summand near change
  have e := real.exposed lamp (H.joined B next).1 l₀.key hit (test j eq) u.key
  have first : (B.F.info q).1=.inner := by
    cases a : (B.F.info q).1 with
    | inner => rfl
    | outer => exact False.elim (ok a)
    | ordinary f => cases (H.ordinary B a).1.symm.trans e.2
    | positive => cases (H.joined B a).1.symm.trans e.2
  exact H.same_inner B first unshift earlier Rhs (e.2.trans eq.symm)

theorem phase_conflict (l₀ : H.West B q₀ a b₀) (next : (B.F.info q₀).1=.positive)
    (lamp : (H.key B q₀.1).atPhase A₀ p) (earlier : (B.F.info q).1=.positive)
    (actual : (H.key B q.1).atPhase A₀ p)
    (u : H.West B q x l) (v : H.East B q' y r)
    (test : H.phaseOK B A₀ p r d')
    (near : Near B.F.N (x+y) z (300*(H.W B).stride))
    (change : Near B.F.N d d' (300*(H.W B).stride))
    (hit : Native w.toScale A₀ p (H.seen B z d b₀)) : False := by
  have real := (H.W B).earlier u.summand v.summand near change
  exact test (real.phase lamp (H.joined B next).2.1 l₀.key hit u.key actual
    (H.joined B earlier).2.1)

end Binding
end
end GSH.GuardScale

