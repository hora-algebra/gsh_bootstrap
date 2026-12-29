module

public import GSH.Mixed.Open

@[expose] public section

/-!
Relate possible episode beginnings and compare their local
readings. A marked beginning can carry an old unresolved past.
The raw syntax need not enumerate eventual future resolutions.
-/
set_option autoImplicit false
namespace GSH.Mixed.Hot
open GSH.Pay GSH.Avoider GSH.Mixed.Cold
open scoped Classical
noncomputable section

variable {α M V D P U I K J Q : Type} {d : Nat}
variable {F : Rules α M D P U I K V d}
variable {B : Desk F Q J} {T : Action α M V}
variable {legal : Geom.Tape α M D d → Prop}

structure Archive (B : Desk F Q J) (T : Action α M V) (legal : Geom.Tape α M D d → Prop) where
  rep : Seat α M D P U K d → Geom.Tape α M D d → Q → Prop
  valid : ∀ ⦃s a p q⦄, rep ⟨s,a⟩ p q → legal (p++s.front.bare)
  cover : ∀ x, legal x → ∃ m, rep m [] B.init ∧ m.state.front.bare=x
  receive : ∀ ⦃s a p q i v⦄, rep ⟨s,a⟩ p q → F.localChoice s a=some (i,v) →
    ¬(F.page s).ends i →
    rep (F.issue T s i v) (p++Wire.bare (F.frontCut s i)) (B.origin ⟨s,a⟩ i v)
  bare : ∀ ⦃s a p q⦄, rep ⟨s,a⟩ p q → Geom.Tape.seals s.unread=0 → (F.page s).closing=T.zero

namespace Archive
variable (G : Archive B T legal)

/-- Geometric tests for individual labels on a single uninterrupted
prefix. Either order of presentation must be possible. -/
def Shared :=
  ∀ ⦃m n p i j x y z⦄, G.rep m p i → G.rep n p j →
    m.state.front.bare=x++y → n.state.front.bare=x++z → y≠z → x≠[] →
    B.Clear m (x.length-1) → B.Clear n (x.length-1) → B.Shared m n x.length

variable (A : Round (Geom.Symbol α M D d) Q J V)
def Proof := ∀ ⦃m p q⦄, G.rep m p q → B.Reads T A m q

def related (x y z : Geom.Tape α M D d) (i j : Q) :=
  (y=z ∧ i=j) ∨ ∃ m n p, y≠z ∧ G.rep m p i ∧ G.rep n p j ∧
    m.state.front.bare=x++y ∧ n.state.front.bare=x++z ∧
    B.Clear m x.length ∧ B.Clear n x.length

variable {G A} {s : State α M D P U d} {a : GSH.Pay.Tape K}
variable {p x y : Geom.Tape α M D d} {i : I} {q : Q} {v : GSH.Pay.Answer K U}

theorem newStart (r : G.rep ⟨s,a⟩ p q) (win : F.localChoice s a=some (i,v))
    (openEnd : ¬(F.page s).ends i)
    (whereAt : (F.page s).pos i=x.length) (e : s.front.bare=x++y) :
    G.rep (F.issue T s i v) (p++x) (B.origin ⟨s,a⟩ i v) ∧
      (F.issue T s i v).state.front.bare=y := by
  obtain ⟨left,right⟩ := Desk.after_current e win whereAt
  have h := G.receive r win openEnd
  rw [left] at h
  exact ⟨h,(F.segment T win openEnd).trans right⟩

variable (G A)
variable {c : (A.query legal).Reader} (H : Interface c P)

def Genesis :=
  ∀ ⦃s a p q⦄, G.rep ⟨s,a⟩ p q → 0<Geom.Tape.seals s.unread →
    ∃ w r, G.rep (F.continuation s) w r ∧ A.Opens w (F.continuation s).state.front.bare r ∧
      c.C.act w=Rules.closeState H s

def model (authority : G.Proof A) (gen : G.Genesis A H) : Model F T H where
  rep := G.rep
  valid := G.valid
  winner := fun _ _ _ _ _ _ rep win => (authority rep).win win
  receive := fun _ _ _ _ _ _ rep win ordinary =>
    ⟨_,(authority rep).origin win ordinary,G.receive rep win ordinary⟩
  fallback := by
    intro s a p q rep no
    apply (authority rep).idle no
    intro eq
    by_cases h : Geom.Tape.seals s.unread=0
    · exact G.bare rep h
    have v : Geom.Tape.Through s.front := Geom.Tape.through (Nat.pos_of_ne_zero h)
    have e := congrArg Geom.Tape.seals eq
    rw [Wire.bare_seals,v.count,Geom.Tape.seals_nil] at e
    contradiction
  genesis := gen

end Archive
end
end GSH.Mixed.Hot
