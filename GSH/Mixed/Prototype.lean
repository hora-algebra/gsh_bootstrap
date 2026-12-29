module

public import GSH.Mixed.Dockets

@[expose] public section

/-!
The order of construction is explicit. The proto-reader has
only a unit external assignment. Its transition period is
selected before a particular full count clock exists. Later
one can check the reading against new external controls.
-/
set_option autoImplicit false
namespace GSH.Mixed.Hot
open GSH.Avoider GSH.Mixed.Cold
open scoped Classical
noncomputable section

variable {α M V D : Type} {d : Nat} {T : Action α M V}

structure Prototype (T : Action α M V) (D : Type) (d : Nat) where
  I : Type
  K : Type
  U : Type
  Q : Type
  J : Type
  W : Type
  origins : Listed Q
  outputs : Listed J
  labels : Listed W
  plan : Rules α M D Unit U I K V d
  desk : Desk plan Q J
  ballot : Ballot (Geom.Symbol α M D d) Q J V W
  legal : Geom.Tape α M D d → Prop
  archive : Archive desk T legal
  checked : Observable legal
  ordinary : ballot.Regular
  probes : archive.Dockets ballot
  shared : archive.Shared

namespace Prototype

variable (N : Prototype T D d)

def rounds := N.ballot.round N.desk.init
def query := N.rounds.query N.legal

theorem verified (hv : Listed V) : N.query.Tests :=
  Archive.Dockets.regular N.probes N.shared N.origins N.outputs hv N.labels N.checked N.ordinary

/-- The choice is simultaneous for all possible late counts. -/
theorem readers (hv : Listed V) : Nonempty N.query.Reader :=
  (N.verified hv).realize

structure Clock (τ reserve : Nat) where
  read : N.query.Reader
  cycle : Cycle read.Display
  budget : Budget cycle d τ reserve

namespace Clock

theorem choose (hv : Listed V) (τ : Nat) {reserve : Nat} (pos : 0<reserve)
    (n : Nat) : ∃ C : N.Clock τ reserve, n<C.budget.m := by
  obtain ⟨c⟩ := N.readers hv
  obtain ⟨cycle⟩ := c.cycle hv
  obtain ⟨b,hi⟩ := Budget.exists_of cycle d τ pos n
  exact ⟨⟨c,cycle,b⟩,hi⟩


variable {g : RawScale} {R : Raw α g} {K : Geom.Control R}
variable {reserve : Nat} {N : Prototype T D g.d}
variable (C : N.Clock K.τ₀ reserve)
variable (small : C.budget.m≤g.base) (div : C.budget.m∣g.period)

def numbers : Meter K := C.budget.meter small div

theorem prepared (hv : Listed V) (stable : Geom.Stable T K) :
    Prepared (C.numbers small div) T C.read :=
  ⟨N.verified hv,stable,C.cycle,C.budget.before,C.budget.trans⟩

variable {P U I Key E L : Type} {F : Rules α M D P U I Key V g.d}
variable {H : Interface C.read P} {B : Desk F N.Q N.J}

/-- The final alphabet of external controls, tests and starts may
depend on the late count. -/
def arguments (hv : Listed V) (stable : Geom.Stable T K)
    (G : Archive B T N.legal)
    (authority : G.Proof N.rounds) (genesis : G.Genesis N.rounds H)
    (s : Setting K F E) (tests : Tests α V L E) (geometric : tests.Supply R)
    {A : Type} (contacts : Literal A (C.numbers small div)
      (G.model N.rounds H authority genesis).link s tests) : Arguments T :=
  ⟨D,P,U,I,Key,_,L,E,A,g,R,K,C.numbers small div,N.query,C.read,H,F,
   (G.model N.rounds H authority genesis).link,s,tests,C.prepared small div hv stable,
   geometric,contacts⟩

end Clock
end Prototype
end
end GSH.Mixed.Hot
