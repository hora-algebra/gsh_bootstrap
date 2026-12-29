module

public import GSH.Mixed.Install
public import GSH.Mixed.Geom.Syntax

@[expose] public section

/-!
Physical fields carry finite controls, not historical tapes.
Choose one historical witness per admissible control, independently
of the suffix. Every complete projected suffix may be appended.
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

structure Platform (B : Desk F (Resume (Geom.Symbol α M D d) Q) J)
    (T : Action α M V) (H : Interface c P) where
  rep : Seat α M D P U K d → Geom.Tape α M D d → Resume (Geom.Symbol α M D d) Q → Prop
  valid : ∀ ⦃s a p q⦄, rep ⟨s,a⟩ p q → legal (p++s.front.bare)
  reads : ∀ ⦃s a p q⦄, rep ⟨s,a⟩ p q → B.Reads T A.restored ⟨s,a⟩ q
  receive : ∀ ⦃s a p q i v⦄, rep ⟨s,a⟩ p q → F.localChoice s a=some (i,v) →
    ¬(F.page s).ends i →
    rep (F.issue T s i v) (p++Wire.bare (F.frontCut s i)) (B.origin ⟨s,a⟩ i v)
  bare : ∀ ⦃s a p q⦄, rep ⟨s,a⟩ p q → s.front.bare=[] → (F.page s).closing=T.zero

  width : Nat
  restore : ∀ i k z r, k.hard=true →
    ∃ w, c.C.act w=H.reset i k z r ∧
      ∀ t : Wire α M D P d, Geom.Tape.WellFormed width t →
      let o := F.reset i k z r
      let s : State α M D P U d := ⟨o,t⟩
      rep ⟨s,F.fresh o⟩ w (A.seat w s.front.bare)

namespace Platform
variable (G : Platform B T H)
variable {s : State α M D P U d} {a : GSH.Pay.Tape K}
variable {p : Geom.Tape α M D d} {i : I} {v : GSH.Pay.Answer K U}

theorem same_rest (win : F.localChoice s a=some (i,v))
    (regular : ¬(F.page s).ends i) : (F.issue T s i v).state.rest=s.rest := by
  have h := Geom.Tape.clear (F.ordinary win regular) (F.issue T s i v).state.unread
  rw [F.future T win] at h
  exact (congrArg Prod.snd h).symm

def placed (m : Seat α M D P U K d) (p : Geom.Tape α M D d) :=
  G.rep m p (A.seat p m.state.front.bare) ∧ Geom.Tape.WellFormed G.width m.state.rest

theorem later (h : G.placed ⟨s,a⟩ p) (win : F.localChoice s a=some (i,v))
    (regular : ¬(F.page s).ends i) :
    G.placed (F.issue T s i v) (p++Wire.bare (F.frontCut s i)) := by
  have eq := ((G.reads h.1).win win).resume (F.nonempty win)
      (by rw [←F.between win]) ((G.reads h.1).origin win regular)
  unfold placed
  rw [F.segment T win regular,eq,same_rest win regular]
  exact ⟨G.receive h.1 win regular,h.2⟩

theorem reset (formed : Geom.Tape.WellFormed G.width s.rest)
    (barrier : 0<Geom.Tape.seals s.unread) :
    ∃ w, G.placed (F.continuation s) w ∧ c.C.act w=Rules.closeState H s := by
  have h : Geom.Tape.Through s.front := Geom.Tape.through barrier
  obtain ⟨l,i,k,⟨z,r⟩,eq,_,hard⟩ := h
  obtain ⟨w,e,m⟩ := G.restore i k z r hard
  refine ⟨w,⟨?_,formed.split.2⟩,?_⟩
  · simpa [Rules.continuation,Rules.past,Rules.restart,eq] using m s.rest formed
  · simp [Rules.closeState,eq,e]

def installed : Installed B T H where
  rep := G.placed
  valid := fun _ _ _ h => G.valid h.1
  reads := fun _ _ _ h => G.reads h.1
  receive := fun _ _ _ _ _ h win regular => G.later h win regular
  bare := fun _ _ _ h => G.bare h.1
  genesis := fun _ _ _ h barrier => G.reset h.2 barrier

def link := G.installed.link

end Platform
end
end GSH.Mixed.Hot
