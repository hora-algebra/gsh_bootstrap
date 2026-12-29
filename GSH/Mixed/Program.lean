module

public import GSH.Mixed.Jump

@[expose] public section

/-!
One step of a chronological episode. Branch predicates are
tested on marked subwords. Their scan spaces need not be the
same and need not expose any of their own transitions as
additional letters in the input alphabet.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
noncomputable section
open scoped Classical
universe u

variable {A Q K V : Type} {R : Sort u}

namespace Capsule
variable {C : Capsule A} {p : List A → R} {g : List A → List A → R}

def applyTo (C : Capsule A) (w : C.State) : List A :=
  if h : ∃ x, C.read x=w then h.choose else []

theorem on_read (x : List A) : C.read (C.applyTo (C.read x))=C.read x := by
  unfold applyTo
  rw [dite_eq_left (show ∃ y, C.read y=C.read x from ⟨x,rfl⟩)]
  exact Classical.choose_spec (show ∃ y, C.read y=C.read x from ⟨x,rfl⟩)

theorem evaluate (h : C.Holds p) (x : List A) : p (C.applyTo (C.read x))=p x :=
  h (on_read _)

theorem evaluate_pair (h : C.Answers g) (x y : List A) :
    g (C.applyTo (C.read x)) (C.applyTo (C.read y))=g x y :=
  h (on_read _) (on_read _)
end Capsule

structure Program (A Q K V : Type) where
  halt : List A → Q → V → Prop
  move : List A → List A → Q → K → Q → Prop
  pay : K → V → V

namespace Program
variable (P : Program A Q K V)

structure Rule (S : Type) (rep : List A → Q → S → Prop) (value : S → V) : Prop where
  live : ∀ x q s, rep x q s →
    (∃ v, P.halt x q v) ∨ ∃ y z k r,
      x=y++z ∧ y≠[] ∧ P.move y z q k r
  stop : ∀ x q s v, rep x q s → P.halt x q v → value s=v
  next : ∀ y z q s k r, rep (y++z) q s → y≠[] →
    P.move y z q k r → ∃ t, rep z r t ∧ value s=P.pay k (value t)

structure Tests : Prop where
  halt : Observable P.halt
  move : Bilateral P.move

theorem test (hq : Listed Q) (hv : Listed V) (hk : Listed K)
    (stop : ∀ q v, Observable (fun x => P.halt x q v))
    (next : ∀ q k r, Bilateral (fun y z => P.move y z q k r)) :
    P.Tests := by
  constructor
  · exact Observable.families hq (fun i => Observable.families hv (stop i))
  · exact Bilateral.families hq (fun i => Bilateral.families hk
      (fun k => Bilateral.families hq (next i k)))

def compile (C D : Capsule A) : Jump A Q K V where
  C := C.pair D
  halt := fun q x => P.halt (C.applyTo x.1) q
  move := fun q x y => P.move (D.applyTo x.2) (D.applyTo y.2) q
  pay := P.pay

variable {P} {S : Type} {rep : List A → Q → S → Prop} {value : S → V}

theorem Rule.realize (good : P.Rule S rep value) (regular : P.Tests) :
    ∃ J : Jump A Q K V, J.Certified S rep value := by
  obtain ⟨⟨C,h⟩,⟨D,d⟩⟩ := regular
  let J := P.compile C D
  have e (x : List A) (q : Q) :
      J.halt q (J.C.read x)=P.halt x q := by
    change P.halt (C.applyTo ((C.pair D).read x).1) q=P.halt x q
    rw [Capsule.pair_read]
    exact congrFun (Capsule.evaluate h _) q
  have g (x y : List A) (q : Q) :
      J.move q (J.C.read x) (J.C.read y)=P.move x y q := by
    change P.move (D.applyTo ((C.pair D).read x).2)
      (D.applyTo ((C.pair D).read y).2) q=P.move x y q
    rw [Capsule.pair_read,Capsule.pair_read]
    exact congrFun (Capsule.evaluate_pair d _ _) q
  refine ⟨J,?_⟩
  constructor
  · intro x q s a
    simpa only [e,g] using good.live x q s a
  · intro x q s v a b
    rw [e] at b
    exact good.stop x q s v a b
  · intro y z q s k r a b c
    rw [g] at c
    exact good.next y z q s k r a b c

theorem Rule.readings (good : P.Rule S rep value) (regular : P.Tests)
    (hq : Listed Q) (hv : Listed V) :
    ∃ C : Capsule A, ∀ x y, C.View x y →
      ∀ w q s t, rep (x++w) q s → rep (y++w) q t → value s=value t := by
  obtain ⟨J,h⟩ := good.realize regular
  obtain ⟨C,res⟩ := h.answers hq hv
  exact ⟨C,fun _ _ e w => res _ _ (e.answer C.holds_read w)⟩

end Program
end
end GSH.Mixed.Cold
