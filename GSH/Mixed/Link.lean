module

public import GSH.Mixed.Cuts

@[expose] public section

/-!
The segment interface includes no prediction of the value
after a future payment. An unfolded episode certifies just its
own ordered instantaneous readings and its next starting data.
-/
set_option autoImplicit false
namespace GSH.Mixed.Hot
open GSH.Pay GSH.Avoider GSH.Mixed.Cold
open scoped Classical
noncomputable section

variable {α M V D P U I K J : Type} {d : Nat}
variable {q : Inquiry (Geom.Symbol α M D d) J V} {c : q.Reader}

/-- s is the remaining geometry with its operative beginning,
a the genuine cache, p the witness prefix on the current
unassigned segment. The two hard cases share restart. -/
structure Link (F : Rules α M D P U I K V d) (T : Action α M V) (H : Interface c P) where
  seen : Cursor K (State α M D P U d) → Geom.Tape α M D d → Prop
  paid : ∀ ⦃s a p i v⦄, seen ⟨s,a⟩ p → F.localChoice s a=some (i,v) →
    Pulse q T p (Wire.bare (F.frontCut s i)) ((F.page s).correction i)
  next : ∀ ⦃s a p i v⦄, seen ⟨s,a⟩ p → F.localChoice s a=some (i,v) →
    ¬(F.page s).ends i → seen (F.issue T s i v) (p++(Wire.bare (F.frontCut s i)))
  idle : ∀ ⦃s a p⦄, seen ⟨s,a⟩ p → F.localChoice s a=none →
    Pulse q T p s.front.bare (F.page s).closing
  restart : ∀ ⦃s a p⦄, seen ⟨s,a⟩ p → 0<Geom.Tape.seals s.unread →
    ∃ r, seen (F.continuation s) r ∧ c.C.act r=Rules.closeState H s

namespace Link
variable {F : Rules α M D P U I K V d} {T : Action α M V} {H : Interface c P}
variable (L : Link F T H)
variable {s : State α M D P U d} {a : Tape K} {p : Geom.Tape α M D d}
variable {i : I} {v : GSH.Pay.Answer K U}

theorem afterHard (test : q.Tests) (laws : Laws T) (here : L.seen ⟨s,a⟩ p)
    (endHere : 0<Geom.Tape.seals s.unread)
    {b : V} (signal : Pulse q T p s.front.bare b) (x : V) :
    ∃ r, L.seen (F.continuation s) r ∧
      H.walk T (c.C.act p,x) s.unread =
        H.walk T (c.C.act r,T.plus (T.act x (Geom.Tape.prod T s.front)) b) s.rest := by
  obtain ⟨r,y,e⟩ := L.restart here endHere
  refine ⟨r,y,?_⟩
  have z : H.walk T (c.C.act p,x) s.front=
      (c.C.act r,T.plus (T.act x (Geom.Tape.prod T s.front)) b) :=
    Prod.ext ((Rules.stopped T H endHere _).trans e.symm)
      (H.closing test laws signal x (Geom.Tape.through endHere))
  rw [←s.combined,H.walk_append,z]

theorem afterPay (test : q.Tests) (laws : Laws T) (here : L.seen ⟨s,a⟩ p)
    (win : F.localChoice s a=some (i,v)) (x : V) :
    ∃ r, L.seen (F.issue T s i v) r ∧
      H.walk T (c.C.act p,x) s.unread =
        H.walk T (c.C.act r,(F.price T s i).read T x)
          (F.issue T s i v).state.unread := by
  have paid := L.paid here win
  by_cases term : (F.page s).ends i
  · obtain ⟨yes,eq,land⟩ := F.terminal T win term
    rw [eq] at paid
    have key : (F.price T s i).mult=Geom.Tape.prod T s.front :=
      congrArg (Geom.Tape.prod T) eq
    rw [land,Effect.read,key]
    exact L.afterHard test laws here yes paid x
  · refine ⟨_,L.next here win term,?_⟩
    have h := H.early test laws paid x (F.ordinary win term)
    conv => lhs; rw [←F.future T win,H.walk_append,h]
    rfl

theorem afterNone (test : q.Tests) (laws : Laws T) (here : L.seen ⟨s,a⟩ p)
    (lose : F.localChoice s a=none) (alone : Geom.Tape.seals s.unread=0) (x : V) :
    (H.walk T (c.C.act p,x) s.unread).2=(F.fallback T s).effect.read T x := by
  have e := L.idle here lose
  rw [(State.all alone).1] at e
  rw [H.early test laws e x alone]
  simp only [Rules.fallback,Effect.read,(State.all alone).1]

end Link
end
end GSH.Mixed.Hot
