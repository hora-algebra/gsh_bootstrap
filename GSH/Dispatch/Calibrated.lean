module

public import GSH.Dispatch.Clocks

@[expose] public section

/-!
Turn displacement demands on the real markers into the exact
address hits and the one conditional coarse address. A stronger
test at distance zero is convenient only when choosing positions
inside an unmarked periodic interval.
-/
set_option autoImplicit false
namespace GSH.Dispatch
open Mixed.PacketSpec Beacon Orbit Tuning Mix.Residues
open scoped Classical
noncomputable section
variable {A M V : Type} {p : Param} {U : Tables p} {n : Nat} {D : Ports U n}
    {L : Lamp A} {a : Factors L} {f g : High.Line A} {d b c z t j k ε q l r δ : Int}
namespace Clock
variable (C : Clock D a) (v : D.Request)

def trigger (δ : Int) := (δ+4)/5

def demand (e : Int) : Demand a where
  absolute := v.normal
  forward := D.E.Y.addr v.future
  backward := 0
  far := C.coarse.addr v.future
  prior := 0
  after := e
  before := max e (12*L.b+1)
  prior_gap := by omega

def fixed (c t : Int) := D.E.coarse C.coarse (t-c) v.future

def ready (δ : Int) (marker : Int → Prop) (c : Int) :=
  D.placed v marker c ∧ ∀ t, Mix.Microscopic.Next marker c t →
    δ≤5*(t-c) → C.fixed v c t

theorem predicted (read : Readings L f c z t)
    (hit : (C.demand v ε).meets c z t) :
    D.placed v (L.right f) c ∧ (c+ε≤t → C.fixed v c t) := by
  obtain ⟨⟨ex,w,_⟩,far,_⟩ := hit
  rw [C.absolute] at ex
  rw [C.forward] at w
  refine ⟨⟨ex,t,read.east,Mix.Carry.Close.of_eq_mod w⟩,fun step => ?_⟩
  have e := far step
  rw [C.rough] at e
  exact e

theorem accepts (cutoff : ε≤trigger δ)
    (ok : (C.demand v ε).Passes d j f c) :
    C.ready v δ (L.right f) c ∧ L.tests d j f c := by
  obtain ⟨z,t,read,hit,passes⟩ := ok
  obtain ⟨placed,e⟩ := C.predicted v read hit
  refine ⟨⟨placed,?_⟩,passes⟩
  intro w mark far
  have eq := Channel.first mark read.east
  subst w
  apply e
  unfold trigger at cutoff
  omega

theorem interior (ok : (C.demand v 0).Passes d j f c)
    (read : Readings L f c z t) : C.fixed v c t := by
  obtain ⟨z',t',r,h,_⟩ := ok
  rw [Channel.first read.east r.east]
  exact (C.predicted v r h).2 (by have := r.east.2.1;omega)

end Clock

end
end GSH.Dispatch
