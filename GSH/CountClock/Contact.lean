module

public import GSH.CountClock.Offer

@[expose] public section

/-!
Arithmetic of an actual encounter. There is no positivity
condition on z and no geometric assumption on the encounter.
-/
set_option autoImplicit false
namespace GSH.CountClock
noncomputable section
open Classical Counter
variable {D E H X U : Type} {c : Nat}
    {n m u v w x y z q a b ξ η : Int}
variable {p : Plan E H X} {v₀ : Name D E H}
    {d : D} {e : E} {h : H} {j : X}

namespace Machine
variable (M : Machine p D U c)
    {t t' : M.T}
variable {M} {l l' w w' : M.Arm}

variable {s : M.Sender} {tgt : M.Receiver}


structure Contact (M : Machine p D U c) (n z : Int) (s : M.Sender) (tgt : M.Receiver) : Prop where
  send : s.valid
  receive : tgt.valid
  count : n=s.age+tgt.age+z*M.s.period

def distinct (s : M.Sender) (tgt : M.Receiver) : Prop :=
  ∀ i, s.slot=some i → tgt.slot≠some i

def intended (s : M.Sender) (tgt : M.Receiver) : Status D E :=
  ⟨s.inc,tgt.inc⟩

theorem shifted_high (u : M.name t=.inr h) :
    M.window.book.tag t=.inr (p.exposed h) := by rw [M.raw,u];rfl

theorem exposed_low (u : M.name t=.inl (d,e)) :
    M.window.book.tag t=.inl (d,e) := by rw [M.raw,u];rfl

namespace Contact
variable (r : M.Contact n z s tgt)
include r

theorem equation : n=s.face.sum M.s tgt.face z := r.count

theorem actual :
    M.window.book.near s.digits tgt.digits (M.window.dec (M.s.comparison n)) :=
  M.window.mismatch rfl (Sender.bound r.send) (Receiver.bound r.receive) (Sender.range r.send) (Receiver.range r.receive)
    (Sender.digit r.send) (Receiver.digit r.receive) r.equation

omit r in
theorem report (r : M.Contact n z (.long l) (.long w)) (d : l.tag≠w.tag) :
    M.report n=some (M.window.book.tag l.tag,M.window.book.tag w.tag) := by
  have left : M.Left l := r.send
  have right : M.Right w := r.receive
  unfold Machine.report
  have close : Close M.layout.sizes.order 2
      (M.layout.encode l.piece+M.layout.encode w.piece) (M.core.limb n) := by
    have q : n=l.face.sum M.s w.face z := r.equation
    rw [q,M.core.read l.face w.face z left.amount right.amount]
    obtain ⟨a,b⟩ := Core.tolerance (s:=M.s) left.toClean.seed right.toClean.seed
    exact ⟨_,a,b,(Int.emod_emod _ _).symm⟩
  rw [M.layout.unequal d left.core right.core close,M.raw,M.raw];rfl

omit r in
theorem both (r : M.Contact n z (.long l) (.long w)) (d : l.tag≠w.tag) :
    M.decision n=intended (.long l) (.long w) := by
  have left : M.Left l := r.send
  have right : M.Right w := r.receive
  have e := r.actual.full left.localize.1 right.localize.1 d left.localize.2.1
    right.localize.2.1 (r.report d)
  rw [M.raw,M.raw] at e
  exact e

omit r in
theorem left (r : M.Contact n z (.long l) tgt) (h : tgt.slot=none) :
    M.decision n=intended (.long l) tgt := by
  have left : M.Left l := r.send
  have p' := (Receiver.blank r.receive h).1
  have q : tgt.inc=none := by cases tgt <;> first | rfl | cases h
  rw [intended,q,Sender.inc,decision]
  rcases M.cases' l.tag with ⟨d,e,k⟩|⟨u,k⟩
  · rw [k]
    exact r.actual.from_left left.localize.1 (exposed_low k) p' _
  · rw [k]
    exact r.actual.empty (left.localize.1.admits (shifted_high k)) p' _

omit r in
theorem right (r : M.Contact n z (.short x) (.long w)) :
    M.decision n=intended (.short x) (.long w) := by
  have right : M.Right w := r.receive
  rw [intended,Receiver.inc,decision]
  rcases M.cases' w.tag with ⟨d,e,k⟩|⟨u,k⟩
  · rw [k]
    exact r.actual.from_right (fun _ => rfl) right.localize.1 (exposed_low k) _
  · rw [k]
    exact r.actual.empty_right (fun _ => rfl) right.localize.1 (shifted_high k) _

theorem raw (d : distinct s tgt) : M.decision n=intended s tgt := by
  cases s with
  | long l =>
    cases tgt with
    | short | extra => exact r.left rfl
    | long w =>
      apply r.both
      intro e
      exact d l.tag rfl (by rw [e];rfl)
  | short x =>
    cases tgt with
    | long w => exact r.right
    | short | extra =>
      exact r.actual.empty (fun s => Compare.permitted.zero s)
        (Receiver.blank r.receive rfl).1 _

end Contact
end Machine
end
end GSH.CountClock

