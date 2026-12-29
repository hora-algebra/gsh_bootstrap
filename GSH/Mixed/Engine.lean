module

public import GSH.Mixed.Core.Instant
public import GSH.Mixed.Core.Interior
public import GSH.Mixed.Core.Ordinary
public import GSH.Mixed.Core.Veto
public import GSH.Avoider.Local

@[expose] public section

/-!
A fixed-word interpretation by chronological episodes (Chapters
22–27). A control includes the remaining structural word or a
pointer thereto. Neither the control nor the election uses the
running observer. The implicit origin of an episode can be the
start, a hard output, or a fresh or installed receipt at a visit.
-/
set_option autoImplicit false
namespace GSH.Mixed
open GSH.Pay GSH.Control GSH.Avoider
open scoped Classical
noncomputable section

/-- At an episode beginning, the non-cache records and the
age-indexed actual tape are separate arguments. -/
structure Cursor (K S : Type) where
  state : S
  tape : Tape K

structure Mark (K S V : Type) extends Cursor K S where
  value : V

structure Effect (M V : Type) where
  mult : M
  add : V

/-- At an unpaid hard a closing transformation is followed
by a fresh control. Only a true end can have no successor. -/
structure Exit (K S M V : Type) where
  effect : Effect M V
  after : Option (Cursor K S)

/-- The episode data. Instructions may be malformed. The common
board contains their factual projections even when their own
validity fails. The slope data are products from the start of
this episode. A terminal has its own payment in place of the
ordinary closing action. -/
structure Engine (I K S M V : Type) where
  limits : Limits
  board : S → Board I K S
  wake : S → Tape K
  paid : S → I → Effect M V
  fallback : S → Exit K S M V
  grade : S → Nat
  remaining : S → M

variable {α I K S M V : Type} {T : Action α M V} {E : Engine I K S M V}
  {c d : Cursor K S} {P Q R : Mark K S V} {x y : V}
  {i j : I} {a : Answer K S} {o : Exit K S M V}

namespace Cursor
def atValue (c : Cursor K S) (x : V) : Mark K S V := ⟨c,x⟩
@[simp] theorem actual (P : Mark K S V) : P.toCursor.atValue P.value=P := rfl
end Cursor

namespace Effect
def read (u : Effect M V) (T : Action α M V) (x : V) :=
  T.plus (T.act x u.mult) u.add

theorem shift (u : Effect M V) (T : Action α M V) (x y : V) :
    u.read T (T.plus x y)=T.plus (T.act x u.mult) (u.read T y) := by
  unfold read
  rw [T.distrib,T.assoc]

def Trim (T : Action α M V) (p : M) (u v : Effect M V) :=
  u.mult=T.mul p v.mult ∧ u.add=v.add

theorem Trim.equal {p : M} {u v : Effect M V} (e : Trim T p u v) (x : V) :
    u.read T x=v.read T (T.act x p) := by
  unfold read
  rw [e.1,e.2,T.action]
end Effect

namespace Engine
variable (E : Engine I K S M V)

def pick (c : Cursor K S) : Option (I × Answer K S) :=
  first E.limits c.tape (E.board c.state).queue

def resume : Answer K S → Cursor K S
  | .stop y => ⟨y,E.wake y⟩
  | .next y A => ⟨y,A⟩

def award (c : Cursor K S) (i : I) (a : Answer K S) : Exit K S M V :=
  ⟨E.paid c.state i,some (E.resume a)⟩

def turn (c : Cursor K S) : Exit K S M V :=
  match E.pick c with
  | none => E.fallback c.state
  | some (i,a) => E.award c i a

theorem wins (hit : E.pick c=some (i,a)) : E.turn c=E.award c i a := by
  rw [turn,hit]

theorem noPay (lost : E.pick c=none) : E.turn c=E.fallback c.state := by
  rw [turn,lost]

def Proper (T : Action α M V) (s : S) (o : Exit K S M V) :=
  match o.after with
  | none => o.effect.mult=E.remaining s
  | some c => E.grade c.state<E.grade s ∧
      T.mul o.effect.mult (E.remaining c.state)=E.remaining s

/-- Local order and product conditions on each possible successor.
The proof of the affine law does not need existence of physical
factorizations or an equation for the final output. -/
structure Valid (T : Action α M V) : Prop where
  idle : ∀ s, E.Proper T s (E.fallback s)
  award : ∀ c i a, i ∈ (E.board c.state).keys → (E.board c.state).valid i →
    ((E.board c.state).action i).run E.limits c.tape=some a →
    E.Proper T c.state (E.award c i a)

/-- A strict decrease guard gives total semantics on arbitrary
data. It is proved redundant on valid engines. -/
def result (T : Action α M V) (c : Cursor K S) (x : V) : V :=
  let o := E.turn c
  let y := o.effect.read T x
  match o.after with
  | none => y
  | some d => if E.grade d.state<E.grade c.state then result T d y else y
termination_by E.grade c.state

def answer (T : Action α M V) (P : Mark K S V) :=
  E.result T P.toCursor P.value

def edge (T : Action α M V) (P Q : Mark K S V) :=
  (E.turn P.toCursor).after=some Q.toCursor ∧
    Q.value=(E.turn P.toCursor).effect.read T P.value

inductive Path (E : Engine I K S M V) (T : Action α M V) : Mark K S V → Mark K S V → Prop
  | base (P : Mark K S V) : Path E T P P
  | more {P Q R : Mark K S V} : E.edge T P Q → Path E T Q R → Path E T P R

variable {E}
theorem Path.trans (h : E.Path T P Q) (k : E.Path T Q R) : E.Path T P R := by
  induction h with
  | base => exact k
  | more step _ ih => exact .more step (ih k)

theorem edge.path (h : E.edge T P Q) : E.Path T P Q := .more h (.base _)

namespace Valid
variable (ok : E.Valid T)
include ok

theorem proper (c : Cursor K S) : E.Proper T c.state (E.turn c) := by
  cases win : E.pick c with
  | none => rw [E.noPay win]; exact ok.idle _
  | some val =>
    obtain ⟨i,a⟩ := val
    have D := E.board c.state
    obtain ⟨_,geometry,run⟩ := (E.board c.state).won win
    rw [E.wins win]
    exact ok.award _ _ _ ((E.board c.state).member win) geometry run

theorem advance (next : (E.turn c).after=some d) :
    E.grade d.state<E.grade c.state ∧
      T.mul (E.turn c).effect.mult (E.remaining d.state)=E.remaining c.state := by
  have := ok.proper c
  unfold Proper at this
  rwa [next] at this

theorem later (next : (E.turn c).after=some d) (x : V) :
    E.result T c x=E.result T d ((E.turn c).effect.read T x) := by
  rw [result]
  simp only [next,(ok.advance next).1,ite_true]

theorem before (step : E.edge T P Q) : E.answer T P=E.answer T Q := by
  unfold answer
  rw [ok.later step.1,step.2]

theorem through (path : E.Path T P Q) : E.answer T P=E.answer T Q := by
  induction path with
  | base => rfl
  | more step _ ih => exact (ok.before step).trans ih

theorem affine (c : Cursor K S) (x y : V) :
    E.result T c (T.plus x y)=T.plus (T.act x (E.remaining c.state)) (E.result T c y) := by
  cases onward : (E.turn c).after with
  | none =>
    have last := ok.proper c
    unfold Proper at last
    rw [onward] at last
    rw [result,result.eq_1 E T c y]
    simp only [onward]
    exact last ▸ (E.turn c).effect.shift T x y
  | some d =>
    have eq := ok.advance onward
    rw [ok.later onward,ok.later onward y,Effect.shift,affine d,T.action,eq.2]
termination_by E.grade c.state
decreasing_by exact eq.1

theorem affine_zero (c : Cursor K S) (x : V) :
    E.result T c x=T.plus (T.act x (E.remaining c.state)) (E.result T c T.zero) := by
  simpa only [T.origin] using ok.affine c x T.zero

theorem same_turn {d : Cursor K S} (same : (E.turn c).after=(E.turn d).after)
    (effect : (E.turn c).effect.read T x=(E.turn d).effect.read T y) :
    E.result T c x=E.result T d y := by
  cases out : (E.turn d).after with
  | none =>
    rw [result,result.eq_1 E T d y]
    simp only [same,out]
    exact effect
  | some a =>
    rw [ok.later (same.trans out),ok.later out,effect]
end Valid
end Engine
end
end GSH.Mixed
