module

public import GSH.PowerTrials.Matching

@[expose] public section

/-!
Uniform projections for all choices of the early command.
The early field can have any finite type. No angular period,
level parameter or tag depends recursively on the final clock.
-/
set_option autoImplicit false
namespace GSH.PowerTrials
open Pulse Pinning
variable {A M V E C : Type} {T : Avoider.Action A M V}
    {K : Kit T C} {P : Config E K.n K.τ}

structure Packing (K : Kit T C) (P : Config E K.n K.τ) where
  get : E → K.Base
  details : E → K.Front
  put : P.J → K.Base → Option K.Front → E
  data : ∀ j d f, get (put j d f)=d
  record : ∀ j d f, details (put j d (some f))=f
  earlier : ∀ j d f, P.before (put j d f)=j

def Packing.atKey (X : Packing K P) (j : P.J) : Input K P j :=
  ⟨X.get,X.details,X.put j,X.data j,X.record j,X.earlier j⟩

abbrev Alphabet (K : Kit T C) (J : Type) := J × K.Base × K.Front

theorem listed (K : Kit T C) {J : Type} (u : Listed J) : Listed (Alphabet K J) :=
  u.prod (K.listedBase.prod K.listedFront)

def pack (K : Kit T C) {J : Type} (P : Config (Alphabet K J) K.n K.τ)
    (embed : P.J → J)
    (h : ∀ j d f, P.before (embed j,d,f)=j) (s : K.Front) : Packing K P where
  get := fun e => e.2.1
  details := fun e => e.2.2
  put := fun j d f => (embed j,d,f.getD s)
  data := fun _ _ _ => rfl
  record := fun _ _ _ => rfl
  earlier := fun _ _ _ => h _ _ _

end GSH.PowerTrials

