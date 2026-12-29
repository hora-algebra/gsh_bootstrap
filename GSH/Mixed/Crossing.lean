module

public import GSH.Mixed.Realizes

@[expose] public section

/-!
An agreeing low need transmit the finite state, observer
and endpoint reports. It does not have to send the old
unbounded history or discharge outstanding questions.
-/
set_option autoImplicit false
namespace GSH.Mixed.Hot
open GSH.Pay GSH.Mixed.Cold
open scoped Classical
noncomputable section

variable {α M V D P U I K J : Type} {g : RawScale} {R : Raw α g}
variable {B : Geom.Control R} {q : Inquiry (Geom.Symbol α M D g.d) J V} {c : q.Reader}
variable {F : Rules α M D P U I K V g.d} {T : Avoider.Action α M V} {H : Interface c P}
variable {Y : Meter B} {L : Link F T H}

abbrev ContactMark (α M V D P U K : Type) (d : Nat) :=
  Mark K (State α M D P U d) V

variable {X Z : ContactMark α M V D P U K g.d}

/-- All data are associated with the very same raw support.
The assigned external control in this segment is ignored unless
there is a real hard closing. -/
structure Crossing (Y : Meter B) (L : Link F T H)
    (X Z : ContactMark α M V D P U K g.d) where
  start : Geom.Tape α M D g.d
  finish : Geom.Tape α M D g.d
  earlier : L.seen X.toCursor start
  later : L.seen Z.toCursor finish
  frame : Geom.Run α
  prior : Geom.Prior
  word : Word α
  left : Wire α M D P g.d
  payload : D × P
  known : Y.Index
  reading : c.Display
  ready : frame.Ready B word prior
  large : 200≤R.top (frame.count R)
  actual : X.state.unread=left++(frame.frame B word prior T payload).emit++Z.state.unread
  pre : H.walk T (c.C.act start,X.value) left=reading
  facts : Y.index frame word prior=known
  post : Y.lookup H T known reading payload=(c.C.act finish,Z.value)

structure Prepared (Y : Meter B) (T : Avoider.Action α M V) (c : q.Reader) : Prop where
  tests : q.Tests
  stable : Geom.Stable T B
  late : ∃ Z : Cycle c.Display, Z.start+6*g.d≤Y.cut ∧ Z.step ∣ Y.m

theorem Crossing.same (h : Crossing Y L X Z) (laws : Laws T) (setup : Prepared Y T c) :
    (F.engine T).answer T X=(F.engine T).answer T Z := by
  obtain ⟨W,lead,div⟩ := setup.late
  unfold Engine.answer
  rw [L.realizes setup.tests laws h.earlier,L.realizes setup.tests laws h.later]
  change (H.walk T (c.C.act h.start,X.value) X.state.unread).2 =
    (H.walk T (c.C.act h.finish,Z.value) Z.state.unread).2
  rw [h.actual,Y.issued H T setup.stable lead div _ _ _ _ h.ready h.large,
    h.pre,h.facts,h.post]

theorem Crossing.switch (h : Crossing Y L X Z) (m : Mark K (State α M D P U g.d) V)
    (start : (F.engine T).LocalTrace T m X)
    (laws : Laws T) (setup : Prepared Y T c) :
    (F.engine T).answer T m=(F.engine T).answer T Z :=
  (start.equal (F.valid laws)).trans (h.same laws setup)

end
end GSH.Mixed.Hot
