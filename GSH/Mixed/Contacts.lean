module

public import GSH.Mixed.Graph
public import GSH.Mixed.LocalTrace

@[expose] public section

/-!
Three chronological justifications for a physical contact.
The direct branch is also used when the two high names agree
but the actual instruction is a direct order. At a soft right
the low alternative is an independent calculation, its origin
the advertised receiver, never the earlier sender's control.
-/
set_option autoImplicit false
namespace GSH.Mixed
open GSH.Avoider GSH.Pay
open scoped Classical
noncomputable section

variable {α I K S M V L R X : Type} {g : RawScale} {A : Raw α g}
  {D : Reading α S K V R} {E : Engine I K S M V} {T : Action α M V}
  {J : Tests α V L R} {i : V ⊕ R} {u z w : Word α} {l : L} {r : R}
  {P Q Y : Mark K S V} {side sender : Hand}

namespace Engine

inductive Alternative (E : Engine I K S M V) (T : Action α M V)
    (side : Hand) (Q Y : Mark K S V) : Prop
  | same (eq : Q=Y)
  | later {Z : Mark K S V} (low : side=.low) (run : E.LocalTrace T Q Z)
      (copy : E.Checkpoint T Z Y)

theorem Alternative.equal (h : E.Alternative T side Q Y) (ok : E.Valid T) :
    E.answer T Q=E.answer T Y := by
  cases h with
  | same eq => rw [eq]
  | later _ run copy => exact (run.equal ok).trans (copy.equal ok)

/-- P is the interpretation before the sending factor and Q
the interpretation after the public cut. Each trace uses the
full suffix under its own starting data. -/
inductive Justification (E : Engine I K S M V) (X : Type) (T : Action α M V)
    (sender receiver : Hand) (P Q : Mark K S V) : Prop
  | direct {U Y} (approach : E.LocalTrace T P U) (script : E.Instruction X T U Y)
      (follow : E.Alternative T receiver Q Y)
  | high {U} (left : sender=.high) (right : receiver=.high)
      (approach : E.LocalTrace T P U) (copied : E.Checkpoint T U Q)
  | port {U p t} (left : sender=.low) (right : receiver=.low)
      (approach : E.LocalTrace T P U) (pass : E.Transparent T U Q p t)
  | closed (left : sender=.low) (right : receiver=.low)
      (through : E.LocalTrace T P Q)

theorem Justification.equal (h : E.Justification X T sender side P Q)
    (ok : E.Valid T) (onto : Onto T) : E.answer T P=E.answer T Q := by
  cases h with
  | direct approach script follow =>
    exact (approach.equal ok).trans
      ((ok.through (script.path onto)).trans (follow.equal ok).symm)
  | high _ _ approach copied => exact (approach.equal ok).trans (copied.equal ok)
  | port _ _ approach pass => exact (approach.equal ok).trans (pass.equal ok)
  | closed _ _ through => exact through.equal ok
end Engine

/-- The word on the right need have only one literal receiving
test at its beginning. No compatible continuation of the parse
is required. -/
structure Contact (J : Tests α V L R) (A : Raw α g)
    (i : V ⊕ R) (l : L) (r : R) (u z w : Word α) : Prop where
  positive : 0<u.length
  bound : u.length ≤ g.limit
  earlier : J.incoming i false u
  sender : J.left i l u
  pads : Iter A.pad z
  receiver : J.received r w

def Input (X : Type) (J : Tests α V L R) (A : Raw α g)
    (D : Reading α S K V R) (E : Engine I K S M V) (T : Action α M V) :=
  ∀ {i l r u z w}, Contact J A i l r u z w →
    E.Justification X T (J.leaving l) (J.coming r)
      (D.start i (u++(z++w))) (D.birth r w)

theorem Input.joint (contact : Input X J A D E T) (ok : E.Valid T) (onto : Onto T) :
    J.Joint A D E T := by
  intro i l u z r w pos bound prev sent pads received
  exact (contact ⟨pos,bound,prev,sent,pads,received⟩).equal ok onto

theorem assembly (slope : D.Slope E T) (valid : E.Valid T) (onto : Onto T)
    (supply : J.Supply A) (contact : Input X J A D E T) :
    ∃ F : System α V R, ∃ γ : Word α → V,
      F.Bounded g.limit ∧
      ∀ x y w, F.graph x y w ↔ y=T.plus (T.act x (T.prod w)) (γ w) :=
  factorization slope valid supply (contact.joint valid onto)

end
end GSH.Mixed
