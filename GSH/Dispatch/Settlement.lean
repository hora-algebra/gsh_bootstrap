module

public import GSH.Dispatch.Plans

@[expose] public section

/-!
§17.2 and §25.4. On a forced command use the actual product
on the structural tape, including stamps. On any other command
keep the table of additive corrections. The test for a command
uses the fields of the computed answer, never the actual observer.
-/
set_option autoImplicit false
namespace GSH.Dispatch
open Mixed Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {A M V H : Type} {T : Avoider.Action A M V} {p : Param}
  {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
open Pulse

abbrev Reading (p : Param) (V H M : Type) (n : Nat) :=
  Result (Call p M V) V H M n

structure Steady (p : Param) (M V H : Type) where
  command : Call p M V
  start : Option H
  amount : M → V

namespace Steady

variable (z : Steady p M V H) (T : Avoider.Action A M V)

def before (r : M) (x : V) (g : M) := T.plus (T.act x (T.mul r g)) (z.amount g)

def move (u : M) : Steady p M V H :=
  {z with amount := fun g => z.amount (T.mul u g)}

theorem advanced (law : Laws T) (r u g : M) (x : V) :
    (z.move T u).before T (T.mul r u) x g=z.before T r x (T.mul u g) := by
  simp only [before,move,law.associative]

end Steady

variable (K : Service T p) (s : Reading p V H M K.n)

def force :=
  Sends T (request (first s.signal.cmd) (last s.signal.cmd)) s.signal.start s.signal

def settle (r : M) : Steady p M V H :=
  ⟨s.signal.cmd,s.signal.start,fun g =>
    if force K s then
      K.B.correct (T.act s.signal.cmd.1.claim (T.mul r g)) s.signal.cmd.1.data.y
    else s.beta T g⟩

theorem direct {i : In p V} {o : Out p M V} {h : Option H}
    (send : Sends T (request i o) h s.signal) (r : M) :
    (settle K s r).command=pair i o ∧ (settle K s r).start=h ∧
      ∀ g, (settle K s r).before T r i.2 g=o.1.y := by
  obtain ⟨e,a,y⟩ := send
  have forced : force K s := by
    unfold force
    rw [e]
    exact ⟨e,rfl,y⟩
  refine ⟨e,a,fun g => ?_⟩
  simp only [Steady.before,settle,ite_eq_left forced,e,request,pair,K.B.cancels]

theorem plus_unique {x y z : V} (law : Laws T)
    (eq : T.plus x y=T.plus x z) : y=z := by
  obtain ⟨w,inv⟩ := law.onto x T.zero
  have e := congrArg (T.plus w) eq
  rw [← T.assoc,← T.assoc,law.comm w x,inv,law.comm T.zero,law.comm T.zero,
    T.origin,T.origin] at e
  exact e

theorem faithful (law : Laws T) :
    (settle K s (s.product T)).amount=s.beta T := by
  funext g
  simp only [settle]
  split
  · rename_i h
    have old := s.acts T law.associative h g
    apply plus_unique (x:=T.act s.signal.cmd.1.claim (T.mul (s.product T) g)) law
    rw [K.B.cancels]
    exact old.symm
  · rfl

theorem exact (law : Laws T) (r : M) (e : r=s.product T) (g : M) (x : V) :
    (settle K s r).before T r x g=s.action T x g := by
  rw [e,Steady.before,faithful _ _ law]
  rfl

def verifies (i : In p V) (o : Out p M V) (check : M → Steady p M V H → Prop) :=
  Sends T (request i o) none s.signal ∨ check (s.product T) (settle K s (s.product T))

theorem offered (i : In p V) (o : Out p M V) (check : M → Steady p M V H → Prop)
    (pass : check (s.product T) (settle K s (s.product T)))
    (w : Reading p V H M K.n) (compatible : Compatible T (request i o) s w) :
    verifies K w i o check := by
  rcases compatible with eq|force
  · exact .inr (eq.symm ▸ pass)
  · exact .inl force

end
end GSH.Dispatch
