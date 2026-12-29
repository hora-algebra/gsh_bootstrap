module

public import GSH.Mixed.After

@[expose] public section

/-!
External assignments can reinstate a prefix within an episode.
This version of the argument requires local one-step tests only on
installed prefixes. The prefix witness can depend on the assigned
control, and can have outstanding proposals which will depend
on the new continuation.
-/
set_option autoImplicit false
namespace GSH.Mixed.Hot
open GSH.Pay GSH.Avoider GSH.Mixed.Cold
open scoped Classical
noncomputable section

variable {α M D V P U I K Q J : Type} {d : Nat}
variable {A : Round (Geom.Symbol α M D d) Q J V}
variable {legal : Geom.Tape α M D d → Prop}
variable {c : (A.query legal).Reader}
variable {F : Rules α M D P U I K V d} {T : Action α M V} {H : Interface c P}
variable {B : Desk F (Resume (Geom.Symbol α M D d) Q) J}

structure Installed (B : Desk F (Resume (Geom.Symbol α M D d) Q) J)
    (T : Action α M V) (H : Interface c P) where
  rep : Seat α M D P U K d → Geom.Tape α M D d → Prop
  valid : ∀ ⦃s a p⦄, rep ⟨s,a⟩ p → legal (p++s.front.bare)
  reads : ∀ ⦃s a p⦄, rep ⟨s,a⟩ p → B.Reads T A.restored ⟨s,a⟩ (A.seat p s.front.bare)
  receive : ∀ ⦃s a p i v⦄, rep ⟨s,a⟩ p → F.localChoice s a=some (i,v) →
    ¬(F.page s).ends i →
    rep (F.issue T s i v) (p++Wire.bare (F.frontCut s i))
  bare : ∀ ⦃s a p⦄, rep ⟨s,a⟩ p → s.front.bare=[] → (F.page s).closing=T.zero
  genesis : ∀ ⦃s a p⦄, rep ⟨s,a⟩ p → 0<Geom.Tape.seals s.unread →
    ∃ w, rep (F.continuation s) w ∧ c.C.act w=Rules.closeState H s

namespace Installed
variable (G : Installed B T H)

def link : Link F T H where
  seen := G.rep
  paid := by
    intro s a p i v rep win
    apply ((G.reads rep).win win).after
    · rw [←F.between win]
    · rw [←F.between win]; exact G.valid rep
  next := G.receive
  idle := by
    intro s a p rep no
    apply ((G.reads rep).idle no (G.bare rep)).after
    · rw [List.append_nil]
    · rw [List.append_nil]; exact G.valid rep
  restart := G.genesis

theorem lands {s : State α M D P U d} {a : GSH.Pay.Tape K}
    {p : Geom.Tape α M D d} {i : I} {v}
    (rep : G.rep ⟨s,a⟩ p) (win : F.localChoice s a=some (i,v))
    (ordinary : ¬(F.page s).ends i) :
    A.seat (p++Wire.bare (F.frontCut s i)) (F.issue T s i v).state.front.bare=
      B.origin ⟨s,a⟩ i v := by
  rw [F.segment T win ordinary]
  exact ((G.reads rep).win win).resume (F.nonempty win)
    (by rw [←F.between win]) ((G.reads rep).origin win ordinary)

end Installed
end
end GSH.Mixed.Hot
