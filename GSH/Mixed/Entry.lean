module

public import GSH.Mixed.Budget

@[expose] public section

/-!
A cold reading over actual words, processed in projected order
with arbitrary external assignments. Cuts in the original word
do not determine a numerical argument at an earlier port. Such
an argument is supplied explicitly at birth.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Avoider
open scoped Classical
noncomputable section

variable {α M V I D P : Type} {g : RawScale} {R : Raw α g} {K : Geom.Control R}
variable {q : Inquiry (Symbol α M D g.d) I V} (c : q.Reader)

/-- A partially settled segment and its actual continuation,
with the observer variable separate from the residual control. -/
structure Entry (P : Type) where
  input : c.Display
  future : Wire α M D P g.d

abbrev Payload (α D P : Type) := Word α → Run α → Prior → D × P

variable {c} (H : Interface c P) (T : Action α M V) (K : Geom.Control R) (y : Payload α D P)

namespace Entry

def result (x : Entry c P) := H.walk T x.input x.future
def value (x : Entry c P) := (x.result H T).2

variable (c)
def root (x : V) (w : Word α) : Entry c P :=
  ⟨(c.C.start,x),K.project w T (y w)⟩

variable {c}
theorem affine (laws : Laws T) (sat : Geom.Stable T K) (x : V) (w : Word α) :
    (root c T K y x w).value H T=
      T.plus (T.act x (T.prod w)) ((root c T K y T.zero w).value H T) := by
  have e := H.affine T c.C.start (K.project w T (y w)) x T.zero
  rw [T.origin,K.project_prod (y w) w laws sat] at e
  exact congrArg Prod.snd e

def proceed (z : Entry c P) (t : Wire α M D P g.d) : Entry c P :=
  ⟨H.walk T z.input t,z.future.drop t.length⟩

theorem next {z : Entry c P} {t u : Wire α M D P g.d} (h : z.future=t++u) :
    z.result H T=(z.proceed H T t).result H T := by
  simp only [result,proceed,h,H.walk_append,List.drop_left]

theorem joint {z w : Entry c P} {t : Wire α M D P g.d}
    (before : z.future=t++w.future) (control : (H.walk T z.input t).1=w.input.1)
    (scalar : (H.walk T z.input t).2=w.input.2) :
    z.result H T=w.result H T := by
  simp only [result,before,H.walk_append,Prod.ext control scalar]

theorem through {z w : Entry c P} {t : Wire α M D P g.d}
    (before : z.future=t++w.future) (last : Tape.Through t)
    (assign : ∃ s, (H.walk T s t).1=w.input.1)
    (scalar : (c.pass T z.input t.bare).2=w.input.2) :
    z.result H T=w.result H T := by
  obtain ⟨s,a⟩ := assign
  obtain ⟨e,f⟩ := H.through T z.input last
  exact joint H T before ((f s).trans a) (e.trans scalar)

end Entry
end
end GSH.Mixed.Cold
