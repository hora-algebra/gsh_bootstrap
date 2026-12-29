module

public import GSH.Mixed.Track

@[expose] public section

/-!
A deterministic state at a prefix. Keep the action of every
unmarked prefix on the joint right scan, including marked
queries requiring a continuation. Instantaneous answers may
have different ranges of applicability on these continuations,
but may not disagree whenever both apply.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open scoped Classical
noncomputable section

variable {A : Type}
universe v
namespace Bilateral
variable {R : Sort v} {f : List A → List A → R}

theorem pending (h : Bilateral f) : Observable f := by
  obtain ⟨C,p⟩ := h
  exact ⟨C,fun _ _ e => funext fun _ => p e rfl⟩

theorem quotient {f : List A → List A → Prop} (h : Bilateral f) :
    Observable (fun p => ∃ t, f p t) :=
  h.pending.map (fun k => ∃ t, k t)

end Bilateral

namespace Capsule

abbrev Prefix (C : Capsule A) := C.State → C.State

variable (C : Capsule A)
def start : C.Prefix := id
def step (s : C.Prefix) (a : A) : C.Prefix := s ∘ C.add a
def run (s : C.Prefix) (x : List A) := x.foldl C.step s

theorem run_eq (s : C.Prefix) (x : List A) : C.run s x=s ∘ C.act x := by
  induction x generalizing s with
  | nil => rfl
  | cons a x ih => exact ih (C.step s a)

@[simp] theorem run_start (x : List A) : C.run C.start x=C.act x :=
  C.run_eq _ _

@[simp] theorem run_act (x y : List A) : C.run (C.act x) y=C.act (x++y) := by
  rw [C.run_eq]
  exact funext fun s => (C.act_append x y s).symm

theorem run_append (s : C.Prefix) (x y : List A) :
    C.run s (x++y)=C.run (C.run s x) y := List.foldl_append

def witness (s : C.Prefix) := C.capture.applyTo s

theorem act_witness (x : List A) : C.act (C.witness (C.act x))=C.act x := by
  have h := C.capture.on_read x
  simp only [capture_read] at h
  exact h

theorem repr {R : Sort v} {f : List A → R} (h : C.Holds f) (x y : List A) :
    f (C.witness (C.act x)++y) = f (x++y) :=
  h (by rw [read_append,read_append,C.act_witness])

theorem residual {R : Sort v} {f : List A → List A → R} (h : C.Answers f)
    (x y z : List A) : f (C.witness (C.act x)++y) z=f (x++y) z :=
  h (by rw [read_append,read_append,C.act_witness]) rfl

end Capsule

variable {I R : Type}

/-- None denotes an unavailable instantaneous interrogation.
Pending can include the applicability questions themselves. -/
structure Inquiry (A I R : Type) where
  pending : List A → List A → I
  instant : List A → List A → Option R

namespace Inquiry

variable (q : Inquiry A I R)
structure Tests : Prop where
  pending : Bilateral q.pending
  instant : Bilateral q.instant
  unique : ∀ ⦃p x y r s⦄, q.instant p x=some r → q.instant p y=some s → r=s

def now (p : List A) : Option R :=
  if h : ∃ r, ∃ x, q.instant p x=some r then some h.choose else none

variable {q}

theorem Tests.asked (t : q.Tests) {p x : List A} {r : R}
    (ok : q.instant p x=some r) : q.now p=some r := by
  have h : ∃ r, ∃ x, q.instant p x=some r := ⟨r,x,ok⟩
  rw [now,dite_eq_left h]
  obtain ⟨y,e⟩ := h.choose_spec
  rw [t.unique e ok]

theorem Tests.now (t : q.Tests) : Observable q.now := by
  unfold Inquiry.now
  exact
    t.instant.pending.map (fun k => if h : ∃ r, ∃ x, k x=some r then some h.choose else none)

variable (q)
structure Reader where
  C : Capsule A
  earlier : C.Holds q.now
  answer : C.Answers q.pending

variable {q}
theorem Tests.realize (t : q.Tests) : Nonempty q.Reader := by
  obtain ⟨C,p⟩ := t.now
  obtain ⟨D,r⟩ := t.pending
  refine ⟨⟨C.pair D,?_,?_⟩⟩
  · intro x y e
    rw [Capsule.pair_read,Capsule.pair_read] at e
    exact p (congrArg Prod.fst e)
  · intro x y u v e f
    rw [Capsule.pair_read,Capsule.pair_read] at e f
    exact r (congrArg Prod.snd e) (congrArg Prod.snd f)

namespace Reader
variable (c : q.Reader)

def now (s : c.C.Prefix) := q.now (c.C.witness s)
def pending (s : c.C.Prefix) (x : List A) := q.pending (c.C.witness s) x

theorem now_act (p : List A) : c.now (c.C.act p)=q.now p :=
  c.earlier (congrFun (c.C.act_witness p) c.C.nil)

theorem pending_act (p x : List A) :
    c.pending (c.C.act p) x=q.pending p x :=
  c.answer (congrFun (c.C.act_witness p) c.C.nil) rfl

theorem at_inquiry (test : q.Tests) {p x y : List A} {r : R}
    (ok : q.instant (p++x) y=some r) :
    c.now (c.C.run (c.C.act p) x)=some r := by
  rw [Capsule.run_act,c.now_act,test.asked ok]

theorem at_later (p x y : List A) :
    c.pending (c.C.run (c.C.act p) x) y=q.pending (p++x) y := by
  rw [Capsule.run_act,c.pending_act]

end Reader
end Inquiry
end
end GSH.Mixed.Cold
