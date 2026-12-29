module

public import GSH.Mixed.Segments

@[expose] public section

/-!
Local conditions on a single board. The finite origin label
may keep the actual recorded history on the incoming segment.
The reset condition uses one newly represented beginning, and
does not include judgments about later successful applications.
-/
set_option autoImplicit false
namespace GSH.Mixed.Hot
open GSH.Pay GSH.Avoider GSH.Mixed.Cold
open scoped Classical
noncomputable section

variable {α M V D P U I K J Q : Type} {d : Nat}
variable {A : Round (Geom.Symbol α M D d) Q J V} {legal : Geom.Tape α M D d → Prop}
variable {c : (A.query legal).Reader}

structure Model (F : Rules α M D P U I K V d) (T : Action α M V) (H : Interface c P) where
  rep : Cursor K (State α M D P U d) → Geom.Tape α M D d → Q → Prop
  valid : ∀ ⦃s a p q⦄, rep ⟨s,a⟩ p q → legal (p++s.front.bare)
  winner : ∀ ⦃s a p q i v⦄, rep ⟨s,a⟩ p q → F.localChoice s a=some (i,v) →
    A.Visible T q (Wire.bare (F.frontCut s i)) (F.beforeStop s i) ((F.page s).correction i)
  receive : ∀ ⦃s a p q i v⦄, rep ⟨s,a⟩ p q → F.localChoice s a=some (i,v) →
    ¬(F.page s).ends i →
    ∃ r, (A.step q (Wire.bare (F.frontCut s i)) (F.beforeStop s i)).fresh=some r ∧
      rep (F.issue T s i v) (p++Wire.bare (F.frontCut s i)) r
  fallback : ∀ ⦃s a p q⦄, rep ⟨s,a⟩ p q → F.localChoice s a=none →
    A.Visible T q s.front.bare [] (F.page s).closing
  genesis : ∀ ⦃s a p q⦄, rep ⟨s,a⟩ p q → 0<Geom.Tape.seals s.unread →
    ∃ w r, rep (F.continuation s) w r ∧ A.Opens w (F.continuation s).state.front.bare r ∧
      c.C.act w=Rules.closeState H s

namespace Model
variable {F : Rules α M D P U I K V d} {T : Action α M V} {H : Interface c P}
variable (B : Model F T H)

def link : Link F T H where
  seen m p := ∃ q, B.rep m p q ∧ A.Opens p m.state.front.bare q
  paid := by
    rintro s a p i v ⟨q,y,z⟩ win
    have h := B.valid y
    change A.Opens p s.front.bare q at z
    rw [F.between win] at h z
    exact (B.winner y win).pulse z h
  next := by
    rintro s a p i v ⟨q,y,z⟩ win ordinary
    obtain ⟨r,t,m⟩ := B.receive y win ordinary
    refine ⟨r,m,?_⟩
    rw [F.segment T win ordinary]
    change A.Opens p s.front.bare q at z
    rw [F.between win] at z
    exact (B.winner y win).opened (F.nonempty win) z t
  idle := by
    rintro s a p ⟨q,y,z⟩ no
    apply (B.fallback y no).pulse
    · rw [List.append_nil]; exact z
    · rw [List.append_nil]; exact B.valid y
  restart := by
    rintro s a p ⟨q,y,_⟩ stop
    obtain ⟨w,r,x,u,e⟩ := B.genesis y stop
    exact ⟨w,⟨r,x,u⟩,e⟩

theorem seen {m : Cursor K (State α M D P U d)} {p : Geom.Tape α M D d} {q : Q}
    (rep : B.rep m p q) (ok : A.Opens p m.state.front.bare q) :
    B.link.seen m p := ⟨q,rep,ok⟩

theorem begins {m : Cursor K (State α M D P U d)} (rep : B.rep m [] A.start) :
    B.link.seen m [] := B.seen rep (A.begins _)

end Model
end
end GSH.Mixed.Hot
