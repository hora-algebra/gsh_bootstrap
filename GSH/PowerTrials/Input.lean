module

public import GSH.Pulse.Priority
public import GSH.Pinning.Scalar

@[expose] public section

/-!
An extra field stores a prefix result only on distant arms.
The command projection is fixed before the trial rows are
selected. The data of the trial itself are those of Pulse.Kit.
-/
set_option autoImplicit false
namespace GSH.PowerTrials
open Pinning Pulse Stages Physical High
variable {A M V E C H : Type} {T : Avoider.Action A M V}
    {K : Kit T C} {P : Config E K.n K.τ}

structure Input (K : Kit T C) (P : Config E K.n K.τ) (j : P.J) where
  get : E → K.Base
  details : E → K.Front
  put : K.Base → Option K.Front → E
  data : ∀ d f, get (put d f)=d
  record : ∀ d f, details (put d (some f))=f
  earlier : ∀ d f, P.before (put d f)=j

variable {j : P.J} (X : Input K P j) (B : Assembly P A K.k)

noncomputable abbrev core := K.core B.F X.get

structure Point (B : Assembly P A K.k) (z : Int) where
  bounds : Digit B.F.N z
  tail : Bool
  mode : tail=true → z=P.D-1
  exhaust : z=P.D-1 → tail=true

/-- Allow the extension if, and only if, the scalar is exactly D-1.
On an ordinary position with this scalar both extrema tests also pass. -/
noncomputable def Point.ofDigit {B : Assembly P A K.k} {z : Int} (b : Digit B.F.N z) : Point B z :=
  ⟨b,decide (z=P.D-1),of_decide_eq_true,decide_eq_true⟩

variable {veto display : Int → Prop} {z : Int}
    {q : Family K.n} {c : Pulse.Offer C V} {f : Line A}
    {R : Rule C V H M K.n}

noncomputable abbrev Plan (X : Input K P j) (B : Assembly P A K.k)
    (R : Rule C V H M K.n) (c : Pulse.Offer C V) (f : Line A) (z : Int) (q : Family K.n) :=
  Choice (core X B).Y (core X B).B R B.F.D c f z (track (core X B).Z f z) q K.m

theorem plan (act : Physical.Info K.n E → Physical.Info K.n E → Directed C V H)
    (p q : Pulse.Extra C V H M K.n) (f : Line A) (z : Int) (c : Pulse.Offer C V) :
    ∃ a, Nonempty (Plan X B (arrange p q ((core X B).recorded act (B.F.read z))) c f z a) :=
  K.choose_ordinary B.F X.get act p q f z c

end GSH.PowerTrials

