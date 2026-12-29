module

public import GSH.Mixed.Realized

@[expose] public section

/-!
From pulse primitives to the final one-star reduction. The
unassigned finite reader and budget are selected before the
large period. No bound on the histories of an installed state
is a premise.
-/
set_option autoImplicit false
namespace GSH.Mixed.Hot.Agenda
open GSH.Pay GSH.Control GSH.Beacon PacketSpec Avoider Cold
open scoped Classical
noncomputable section
variable {α M D K U V J P : Type} {d L : Nat} {p : Param} {T : Action α M V}
variable (G : Agenda T p D K U J d)

structure Ready (L : Nat) : Prop where
  letters : Listed α
  actions : Listed M
  outputs : Listed V
  inputs : Listed D
  keys : Listed K
  origins : Listed U
  fields : Listed J
  marked : G.Finite
  same : G.Synchronized L

abbrev queries (L : Nat) := G.round.query (Segment L)

theorem verified (r : G.Ready L) : (G.queries L).Tests :=
  tests r.same r.marked r.origins r.keys r.fields r.outputs r.letters r.actions r.inputs

structure Clock (L τ reserve : Nat) where
  read : (G.queries L).Reader
  cycle : Cycle read.Display
  budget : Budget cycle d τ reserve

theorem clocks (r : G.Ready L) (τ : Nat) {reserve : Nat} (pos : 0<reserve)
    (n : Nat) : ∃ C : G.Clock L τ reserve, n<C.budget.m := by
  obtain ⟨c⟩ := (G.verified r).realize
  obtain ⟨cycle⟩ := c.cycle r.outputs
  obtain ⟨b,hi⟩ := Budget.exists_of cycle d τ pos n
  exact ⟨⟨c,cycle,b⟩,hi⟩

variable {g : RawScale} {R : Raw α g} {B : Geom.Control R}
variable {reserve : Nat} {G : Agenda T p D K U J g.d}
variable (C : G.Clock L B.τ₀ reserve)

variable (small : C.budget.m≤g.base) (div : C.budget.m∣g.period)
namespace Clock

def numbers : Meter B := C.budget.meter small div

theorem prepared (ready : G.Ready L) (stable : Geom.Stable T B) :
    Prepared (C.numbers small div) T C.read :=
  ⟨G.verified ready,stable,C.cycle,C.budget.before,C.budget.trans⟩

variable {E A W : Type} (H : Handoff L C.read P)

/-- Physical tests may refer to the compiled state after
the clock period is fixed. -/
def arguments (ready : G.Ready L) (stable : Geom.Stable T B)
    (s : Setting B (G.real H.witness) E) (tests : Tests α V W E) (geometric : tests.Supply R)
    (contacts : Literal A (C.numbers small div) (G.transfer H) s tests) : Arguments T :=
  ⟨D,P,Root α M D U g.d,Nat,K,_,W,E,A,g,R,B,C.numbers small div,
    G.queries L,C.read,H.gate,G.real H.witness,G.transfer H,s,tests,
    C.prepared small div ready stable,geometric,contacts⟩

theorem graph (ready : G.Ready L) (stable : Geom.Stable T B)
    (s : Setting B (G.real H.witness) E) (tests : Tests α V W E) (geometric : tests.Supply R)
    (contacts : Literal A (C.numbers small div) (G.transfer H) s tests) (laws : Laws T) :
    ∃ F : System α V E, ∃ γ : Word α → V, F.Bounded g.limit ∧
      ∀ x y w, F.graph x y w ↔ y=T.plus (T.act x (T.prod w)) (γ w) :=
  (C.arguments small div H ready stable s tests geometric contacts).graph laws
end Clock
end
end GSH.Mixed.Hot.Agenda

