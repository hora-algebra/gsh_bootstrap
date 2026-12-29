module

public import Std

@[expose] public section

/-!
A finite-history receipt model for Sections 21.2–4, 24.1, 26.4–5.
The unit of age is an actual visit, including a shortened arrival.
An offer carries already determined non-cache data (tests and the
affine action on the same future word). An earlier failure of the
non-cache tests leaves no offer at this event. The mandatory H read,
all requests for installation and the resulting cache changes are
computed here, not assumed.

This is a semantics for a *fixed* future and a family of candidate
events on its ordinary orbit. It does not implement the discovery of
events or reading of literal comparison cells.
-/
set_option autoImplicit false
namespace GSH.Pay

structure Limits where
  R : Nat -- R_l
  d : Nat -- ℓ_max
  k : Nat -- K_s
  H : Nat -- ℓ_H
  age : 0 < R
  window : R < d
  reserve : 0 < k
  veryLong : 2*d ≤ H

inductive Goal where
  | orbit (n : Nat)
  | general (n rank : Nat)
  | terminal
  deriving DecidableEq, Repr

/-- A real packet's remaining count is obtained by subtraction at
installation, never by starting its countdown again. No test of the
actual later terminal or general cap is made here. -/
def Goal.adjust (L : Limits) (age : Nat) : Goal → Option Goal
  | .orbit n => if age < n ∧ n ≤ L.d then some (.orbit (n-age)) else none
  | .general n r =>
      if age+L.k ≤ n ∧ n ≤ L.d ∧ 0 < r then some (.general (n-age) r) else none
  | .terminal => if age < L.d then some .terminal else none

def Goal.explicitOK (L : Limits) : Goal → Bool
  | .orbit n => decide (0 < n ∧ n ≤ 30*L.H)
  | .general n r => decide (L.k ≤ n ∧ n ≤ 30*L.H ∧ 0 < r)
  | .terminal => false

theorem age_orbit {L : Limits} {n a t : Nat}
    (ok : Goal.adjust L a (.orbit n) = some (.orbit t)) :
    0 < t ∧ a+t = n ∧ n ≤ L.d := by
  simp only [Goal.adjust] at ok; split at ok
  · cases ok; omega
  · contradiction

theorem age_reference {L : Limits} {n r a t s : Nat}
    (ok : Goal.adjust L a (.general n r) = some (.general t s)) :
    L.k ≤ t ∧ a+t = n ∧ n ≤ L.d ∧ s=r ∧ 0 < r := by
  simp only [Goal.adjust] at ok; split at ok
  · cases ok; omega
  · contradiction

theorem age_terminal {L : Limits} {a : Nat} :
    Goal.adjust L a .terminal = some .terminal ↔ a < L.d := by
  simp [Goal.adjust]

structure Packet (α : Type) where
  target : Goal
  raw : α

/-- V keeps its original packet as well as its remaining count and
age. This allows later checks to use the genuine terminal cutoff. -/
inductive Owner (α : Type) where
  | v (original : Packet α) (age : Nat) (remaining : Goal)
  | h (explicit : Packet α)

inductive Order (α : Type) where
  | skip
  | recallV (age : Nat)
  | issueH (data : Packet α)

inductive Mode where
  | orbitH (age : Nat)
  | orbitV (postAge : Nat)
  | generalH
  | generalV
  | terminalV
  deriving DecidableEq, Repr

abbrev Tape (α : Type) := Nat → Option (Packet α)

namespace Tape
variable {α : Type}

/-- Ages start at zero at the issuing checkpoint. The exclusive
width w in Shared is separate from the maximum read age. -/
def Shared (w : Nat) (A B : Tape α) : Prop := ∀ a, a < w → A a = B a
def cut (n : Nat) (A : Tape α) : Tape α :=
  fun a => if a < n then A a else none

def advance (m : Nat) (newer A : Tape α) : Tape α :=
  fun a => if a < m then newer a else A (a-m)

def lookup (L : Limits) (A : Tape α) (a : Nat) :=
  if L.R ≤ a ∧ a < L.d then A a else none

theorem cut_idem (A : Tape α) (w : Nat) : cut w (cut w A) = cut w A := by
  funext a; unfold cut; split <;> rfl

theorem shared_cut (w : Nat) (A : Tape α) : Shared w A (cut w A) := by
  intro i h; simp [cut,h]

theorem trunc {A B : Tape α} {w m z : Nat} (agree : Shared w A B)
    (enough : z ≤ m+w) (newer : Tape α) :
    cut z (advance m newer A) = cut z (advance m newer B) := by
  funext a; unfold cut
  split
  · unfold advance; split
    · rfl
    · apply agree; omega
  · rfl

theorem lookup_pos {L : Limits} {A : Tape α} {a : Nat} {p : Packet α}
    (ok : lookup L A a = some p) : L.R ≤ a ∧ a < L.d ∧ A a = some p := by
  unfold lookup at ok
  split at ok
  · exact ⟨by omega,by omega,ok⟩
  · contradiction

theorem lookup_not_current {L : Limits} {A : Tape α} {a : Nat} {p : Packet α}
    (ok : lookup L A a = some p) : 0 < a := by
  have := (lookup_pos ok).1
  have := L.age
  omega

theorem lookup_below {L : Limits} {A : Tape α} {w a : Nat} {p : Packet α}
    (ok : lookup L (cut w A) a = some p) : a < w := by
  have e := (lookup_pos ok).2.2
  unfold cut at e
  split at e
  · assumption
  · contradiction
end Tape

/-- width is exclusive. In particular no V call can see the post of
the V issuing it. At an H orbit hit even a failed installation must
have the geometric witness. -/
def Mode.width (L : Limits) : Mode → Nat
  | .orbitH a => min L.d (a+1)
  | .orbitV b => min L.d (max 1 b)
  | .generalH | .generalV => 1
  | .terminalV => 0

/-- A positive visit count is necessary for an ordinary payment. A
terminal in the same block does not preclude a transfer. -/
def Mode.ready {α : Type} (L : Limits) (m : Nat) (T : Tape α) : Mode → Bool
  | .orbitH a => decide (0 < m) && (Tape.lookup L T a).isSome
  | .orbitV b => decide (0 < m ∧ 0 < b)
  | .generalH | .generalV => decide (0 < m)
  | .terminalV => true

/-- Available installations. An H can install only V, and on its
own witness. A general V can install only an explicit H. -/
def Mode.permit {α : Type} : Mode → Order α → Bool
  | .orbitH a, .recallV b => decide (a=b)
  | .orbitV _, .recallV _ => true
  | .orbitV _, .issueH _ => true
  | .generalV, .issueH _ => true
  | _, _ => false

namespace Order
variable {α : Type}

def prepare (L : Limits) (T : Tape α) : Order α → Option (Owner α)
  | .skip => none
  | .issueH p => if p.target.explicitOK L then some (.h p) else none
  | .recallV a => do
      let packet ← Tape.lookup L T a
      let remaining ← packet.target.adjust L a
      some (.v packet a remaining)

theorem acquired {L : Limits} {T : Tape α} {a b : Nat} {p : Packet α} {g : Goal}
    (h : prepare L T (.recallV a) = some (.v p b g)) :
    a=b ∧ Tape.lookup L T a = some p ∧ p.target.adjust L a = some g := by
  unfold prepare at h
  cases h1 : Tape.lookup L T a with
  | none => simp [h1] at h
  | some p =>
    cases h2 : p.target.adjust L a with
    | none => simp [h1,h2] at h
    | some g =>
      simp [h1,h2] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      exact ⟨rfl,rfl,h2⟩
end Order

/-- The non-cache slot data may be arbitrary. cell includes permission,
forecast lifespan, effective row equality and other instantaneous tests.
give includes the correction at payment and all retained non-cache
controls. It can depend on the actual installation. -/
structure Receipt (α S : Type) where
  mode : Mode
  order : Order α
  cell : Owner α → Bool
  give : Option (Owner α) → S

/-- No decision of a subsequent payment is needed by the present
transition. -/
inductive Answer (α S : Type) where
  | stop (output : S)
  | next (state : S) (cache : Tape α)

structure Offer (α S : Type) where
  command : Receipt α S
  span : Nat
  newer : Tape α

namespace Receipt
variable {α S : Type}

def install (L : Limits) (r : Receipt α S) (T : Tape α) :=
  if r.mode.permit r.order then
    match r.order.prepare L T with
    | some x => if r.cell x then some x else none
    | none => none
  else none

def act (L : Limits) (r : Receipt α S) (m : Nat) (T : Tape α) : Option (Answer α S) :=
  if r.mode.ready L m T then
    if r.mode = .terminalV then some (.stop (r.give none))
    else
      let child := r.install L T
      let retained := match child with
        | none => Tape.cut 1 T
        | some (.v _ a _) => Tape.cut (a+1) T
        | some (.h _) => T
      some (.next (r.give child) retained)
  else none

theorem failed_child {L : Limits} {r : Receipt α S} {T : Tape α} {m : Nat}
    (ok : r.mode.ready L m T) (ordinary : r.mode ≠ .terminalV)
    (miss : r.install L T = none) :
    r.act L m T = some (.next (r.give none) (Tape.cut 1 T)) := by
  simp [act,ok,ordinary,miss]

theorem regardless {L : Limits} {r : Receipt α S} {T : Tape α} {m : Nat}
    (ok : r.mode.ready L m T) : ∃ a, r.act L m T = some a := by
  simp only [act,ok, ite_true]
  split <;> exact ⟨_,rfl⟩

theorem offered {L : Limits} {r : Receipt α S} {T : Tape α} {m : Nat}
    {a : Answer α S} (ok : r.act L m T = some a) : r.mode.ready L m T := by
  unfold act at ok
  split at ok
  · assumption
  · contradiction
end Receipt

namespace Offer
variable {α S : Type}

def incoming (L : Limits) (e : Offer α S) (A : Tape α) :=
  Tape.cut (e.command.mode.width L) (Tape.advance e.span e.newer A)

def run (L : Limits) (e : Offer α S) (A : Tape α) :=
  e.command.act L e.span (e.incoming L A)

/-- The width comparison is the only dependency bound used by the
free-checkpoint deletion proof. -/
def safe (L : Limits) (e : Offer α S) (w : Nat) : Prop :=
  e.command.mode.width L ≤ e.span+w

theorem agrees {L : Limits} {e : Offer α S} {A B : Tape α} {w : Nat}
    (h : Tape.Shared w A B) (safe : e.safe L w) : e.run L A = e.run L B := by
  unfold run incoming
  rw [Tape.trunc h safe e.newer]

theorem mandatory {L : Limits} {e : Offer α S} {A : Tape α} {a : Nat}
    {x : Answer α S} (on : e.command.mode = .orbitH a)
    (ok : e.run L A = some x) :
    ∃ p, L.R ≤ a ∧ a < L.d ∧ Tape.advance e.span e.newer A a = some p := by
  have ready := Receipt.offered ok
  rw [on] at ready
  simp only [Mode.ready, Bool.and_eq_true] at ready
  cases avail : Tape.lookup L (e.incoming L A) a with
  | none => simp [avail] at ready
  | some p =>
    obtain ⟨l,r,record⟩ := Tape.lookup_pos avail
    have young := Tape.lookup_below (A:=Tape.advance e.span e.newer A) avail
    unfold incoming Tape.cut at record
    rw [ite_eq_left young] at record
    exact ⟨p,l,r,record⟩

/-- A V really cannot recover its own packet on the next call, even
if a successful installation would otherwise pass immediate checks. -/
theorem later {L : Limits} {e : Offer α S} {A : Tape α} {p : Packet α} {g : Goal}
    {a b : Nat} (kind : e.command.mode = .orbitV b)
    (ok : e.command.install L (e.incoming L A) = some (.v p a g)) : a < b := by
  unfold Receipt.install at ok
  split at ok
  · cases action : e.command.order with
    | skip => simp [action,Order.prepare] at ok
    | issueH packet =>
      rw [action] at ok
      simp only [Order.prepare] at ok
      cases allowed : Goal.explicitOK L packet.target with
      | false => simp [allowed] at ok
      | true =>
        simp only [allowed,ite_true] at ok
        split at ok <;> cases ok
    | recallV age =>
      rw [action] at ok
      generalize hp : Order.prepare L (e.incoming L A) (.recallV age) = pre at ok
      cases pre with
      | none => contradiction
      | some y =>
        simp only at ok
        split at ok
        · cases ok
          obtain ⟨rfl,lookup,_⟩ := Order.acquired hp
          have pos := Tape.lookup_not_current lookup
          have bound := Tape.lookup_below (A:=Tape.advance e.span e.newer A) lookup
          rw [kind] at bound
          simp only [Mode.width] at bound
          omega
        · contradiction
  · contradiction

end Offer
end GSH.Pay
