module

public import GSH.Mixed.Core.Transfer

@[expose] public section

/-!
Move an active issue point to an interior checkpoint. The win on
the original episode is evaluated at that episode's start, with
original elapsed counts. The forced win is evaluated on a genuinely
different, shorter episode. Extra old entries, and all the unrelated
later qualifications, may be different.
-/
set_option autoImplicit false
namespace GSH.Pay
variable {I α S : Type}

theorem Mode.keep {L : Limits} {u v : Nat} {m : Mode} (A : Tape α)
    (proper : (0 < u ∧ 0 < v) ∨ m = .terminalV) :
    m.ready L u A = m.ready L v A := by
  rcases proper with ⟨x,y⟩|h
  · cases m <;> simp [Mode.ready,x,y]
  · rw [h]; rfl

namespace Receipt
variable {r s : Receipt α S} {L : Limits} {T : Tape α}

structure Equivalent (L : Limits) (r s : Receipt α S) (T : Tape α) : Prop where
  kind : r.mode = s.mode
  issue : r.install L T = s.install L T
  outcome : ∀ x, r.give x = s.give x

theorem repeated (L : Limits) (r : Receipt α S) (T : Tape α) :
    Equivalent L r r T := ⟨rfl,rfl,fun _ => rfl⟩

theorem identical (L : Limits) (T : Tape α) (kind : r.mode = s.mode)
    (order : r.order = s.order) (gate : r.cell = s.cell)
    (outcome : ∀ x, r.give x = s.give x) : Equivalent L r s T :=
  ⟨kind,by simp only [install,kind,order,gate],outcome⟩

theorem suppress (kind : r.mode = s.mode)
    (miss : r.install L T = none) (disabled : s.order = .skip)
    (outcome : ∀ x, r.give x = s.give x) : Equivalent L r s T := by
  refine ⟨kind,?_,outcome⟩
  rw [miss]
  simp only [install,disabled,Order.prepare]
  split <;> rfl

theorem Equivalent.act {u v : Nat} (same : Equivalent L r s T)
    (proper : (0 < u ∧ 0 < v) ∨ r.mode = .terminalV) :
    r.act L u T = s.act L v T := by
  unfold Receipt.act
  rw [Mode.keep T proper,same.kind,same.issue,funext same.outcome]

end Receipt

namespace Offer

/-- The actual cache after t ordinary intervening visits, without
pruning. At q the position q itself has age zero. m is the remaining
number of arrivals, t+m the original number. -/
def view (A : Tape α) (e : Offer α S) (t m : Nat) : Tape α :=
  Tape.advance t (fun a => e.newer (m+a)) A

variable {e f : Offer α S} {A B : Tape α} {L : Limits} {t w : Nat}

/-- From the common approach we need equality only of recent actual
entries through the geometric request. The earlier cache is allowed
to have been truncated by any permitted restrictions. -/
structure Aperture (L : Limits) (A B : Tape α) (e f : Offer α S) (t w : Nat) : Prop where
  splitAt : e.span = t+f.span
  live : 0 < f.span ∨ f.command.mode = .terminalV
  kind : e.command.mode = f.command.mode
  later : ∀ a, a < f.span → a < f.command.mode.width L → e.newer a = f.newer a
  common : Tape.Shared w (view A e t f.span) B
  width : f.safe L w

theorem Aperture.incoming (s : Aperture L A B e f t w) :
    e.incoming L A = f.incoming L B := by
  funext a
  unfold Offer.incoming Tape.cut
  rw [s.kind]
  split
  · rename_i bound
    unfold Tape.advance
    by_cases newEntry : a < f.span
    · rw [ite_eq_left (by have := s.splitAt; omega : a < e.span),ite_eq_left newEntry]
      exact s.later a newEntry bound
    · have width : f.command.mode.width L ≤ f.span+w := s.width
      rw [ite_eq_right newEntry,←s.common (a-f.span) (by omega)]
      unfold view Tape.advance
      have len := s.splitAt
      by_cases lately : a < e.span
      · rw [ite_eq_left lately,ite_eq_left (by omega : a-f.span < t)]
        simp [Nat.add_sub_of_le (by omega : f.span ≤ a)]
      · rw [ite_eq_right lately,ite_eq_right (by omega : ¬a-f.span < t)]
        simp [show a-e.span=a-f.span-t by omega]
  · rfl

theorem Aperture.run (s : Aperture L A B e f t w)
    (agreement : Receipt.Equivalent L e.command f.command (f.incoming L B)) :
    e.run L A = f.run L B := by
  unfold Offer.run
  rw [s.incoming]
  apply agreement.act
  rcases s.live with pos|term
  · have := s.splitAt
    exact Or.inl ⟨by omega,pos⟩
  · exact Or.inr (s.kind.trans term)

theorem Aperture.fixed (s : Aperture L A B e f t w) (cmd : e.command = f.command) :
    e.run L A = f.run L B := by
  apply s.run
  rw [cmd]
  exact Receipt.repeated _ _ _

end Offer

/-- Transfer with a real age offset t, including a possible disabled
installation after a failed proposal at a mandatory H read. Repeating
the argument at each later intervention is unnecessary, since the
entire normalized public state and cache agree after the first. -/
theorem resized_payment {L : Limits} {C : Program I α S}
    {D F : Board I α S} {x y : S} {A B : Tape α} {i j : I}
    {u : Answer α S} {t w : Nat}
    (orig : C.queue x = D.queue) (transferred : C.queue y = F.queue)
    (winner : first L A D.queue = some (i,u))
    (columns : D.E.Suffix F.E i j) (issued : F.E.role j = .old)
    (early : F.E.finish j < F.E.hits j) (ending : F.E.hits j ≤ F.E.stop)
    (duration : F.E.terminal j →
      F.E.block F.E.stop - F.E.start j ≤ D.E.block D.E.stop - D.E.start i ∧ D.E.T ≤ F.E.T)
    (listed : j ∈ F.keys) (geometry : F.valid j)
    (access : Offer.Aperture L A B (D.action i) (F.action j) t w)
    (agreement : Receipt.Equivalent L (D.action i).command (F.action j).command
      ((F.action j).incoming L B)) (n : Nat) :
    first L B F.queue = some (j,u) ∧
    (C.run L (n+1) x A).events.tail = (C.run L (n+1) y B).events.tail ∧
    (C.run L (n+1) x A).output = (C.run L (n+1) y B).output := by
  obtain ⟨wins,_,effect⟩ := D.won winner
  have paid := D.E.resumes F.E wins columns issued early ending duration
  have moved : (F.action j).run L B = some u := by
    rw [←access.run agreement]; exact effect
  have target := F.paid paid listed geometry moved
  exact ⟨target,C.after_crossing L (orig.symm ▸ winner) (transferred.symm ▸ target) n⟩

end GSH.Pay
