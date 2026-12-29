module

public import GSH.Mixed.Core.IntervalsTrace
public import GSH.Mixed.Core.Calendar
public import GSH.Mixed.Core.Interior

@[expose] public section

/-!
Dating actual successful transactions in a finite run. A candidate
that failed a mandatory cache test, even if otherwise valid, does
not give a successful interval. Installations are read directly from
the receipt operation.
-/
set_option autoImplicit false
namespace GSH.Control.Calendar
open GSH.Recall
variable {I : Type} {E : Episode I} {P : Line} {C : Calendar E P}
    {u : I} {δ g s n H T : Nat}

def stampAward (E : Episode I) (u : I) (date : Nat) (k : Kind) : Award :=
  ⟨2*E.start u + (if E.role u=.slot then 1 else 0),date,k,decide (E.role u=.old)⟩

theorem issued_age (m : P.Measured δ g) (issue : Issue C δ u s n)
    (large : 2000 ≤ H) (count : n ≤ 30*H) (length : 31*H ≤ T) (kind : Kind) :
    (stampAward E u (C.reached (C.stamp (E.hits u))) kind).Valid T := by
  have older := (issue.age m).1
  have early : E.start u ≤ E.last u := E.monotone (E.ordered u)
  have positive := issue.positive
  have bound := issue.lifespan m large count
  have h := P.arrive C.origin issue.name.live
  have hit : E.hit u=C.offset+P.label C.origin (C.stamp (E.hits u)) := C.labels _
  unfold Calendar.reached at *
  constructor <;> simp only [stampAward] <;> split <;> omega

theorem terminal_age (eligible : E.Timely u) (term : E.terminal u)
    (bound : E.T+1 ≤ T) :
    (stampAward E u (E.block E.stop+1) .low).Valid T := by
  have age := eligible.terminalShort term
  have before : E.start u ≤ E.block E.stop :=
    E.monotone (Nat.le_trans (E.ordered u)
      (Nat.le_trans (Nat.le_of_lt eligible.active) eligible.inSegment))
  constructor <;> simp only [stampAward] <;> split <;> omega

end GSH.Control.Calendar

namespace GSH.Pay
open GSH.Recall
variable {I α S : Type}

def Owner.kind : Owner α → Kind
  | .h _ => .high
  | .v .. => .low

def Mode.kind : Mode → Kind
  | .orbitH _ | .generalH => .high
  | _ => .low

theorem Receipt.noHigh (r : Receipt α S) (L : Limits) (T : Tape α)
    (birth : r.mode.kind=.high) : (r.install L T).map Owner.kind ≠ some .high := by
  cases m : r.mode <;> simp [m,Mode.kind] at birth
  · unfold install
    rw [m]
    cases e : r.order with
    | skip | issueH _ => simp [Mode.permit]
    | recallV a =>
      cases p : Order.prepare L T (.recallV a) with
      | none => simp
      | some z =>
        cases z with
        | h y =>
          unfold Order.prepare at p
          cases h : Tape.lookup L T a with
          | none => simp [h] at p
          | some t =>
            cases age : t.target.adjust L a <;> simp [h,age] at p
        | v x b t => simp [Mode.permit,Owner.kind]
  · unfold install
    rw [m]
    cases e : r.order <;> simp [Mode.permit]

theorem Offer.successor {L : Limits} {T U : Tape α} {x : S} {e : Offer α S}
    (paid : e.run L T=some (.next x U)) :
    x=e.command.give (e.command.install L (e.incoming L T)) ∧ e.command.mode≠.terminalV := by
  unfold Offer.run Receipt.act at paid
  split at paid
  · split at paid
    · cases paid
    · rename_i ordinary
      simp at paid
      exact ⟨paid.1.symm,ordinary⟩
  · contradiction

theorem chosen {L : Limits} {T : Tape α} {queue : List (I × Offer α S)}
    {i : I} {r : Answer α S} (firstOne : first L T queue=some (i,r)) :
    ∃ e, (i,e)∈queue ∧ e.run L T=some r := by
  induction queue with
  | nil => contradiction
  | cons head tail ih =>
    obtain ⟨j,u⟩ := head
    rw [first] at firstOne
    cases h : u.run L T with
    | none =>
      simp only [h] at firstOne
      obtain ⟨e,q,k⟩ := ih firstOne
      exact ⟨e,List.mem_cons_of_mem _ q,k⟩
    | some v =>
      simp [h] at firstOne
      obtain ⟨rfl,rfl⟩ := firstOne
      exact ⟨u,by simp,h⟩

/-- The local incidence data to date candidates in a state.
The validity of age is established above from the ordinary
designation or the actual terminal cutoff. -/
structure Reporting (C : Program I α S) (T : Nat) where
  time : S → Nat
  held : S → Option Kind
  note : S → I → Award
  age : ∀ x i e, (i,e)∈C.queue x → (note x i).Valid T
  starts : ∀ x i e, (i,e)∈C.queue x → 2*time x ≤ (note x i).born
  earlier : ∀ x i e, (i,e)∈C.queue x → (note x i).installed →
    (note x i).born=2*time x ∧ held x=some (note x i).kind
  direction : ∀ x i e, (i,e)∈C.queue x → (note x i).kind=e.command.mode.kind
  clock : ∀ x i e, (i,e)∈C.queue x → e.command.mode≠.terminalV → ∀ child,
    time (e.command.give child)=(note x i).hit
  next : ∀ x i e, (i,e)∈C.queue x → e.command.mode≠.terminalV → ∀ child,
    held (e.command.give child)=child.map Owner.kind

namespace Reporting
variable {C : Program I α S} {T : Nat}
    (H : Reporting C T) (L : Limits)

def log : Nat → S → Tape α → List Award
  | 0,_,_ => []
  | n+1,x,A =>
      match first L A (C.queue x) with
      | none => []
      | some (i,.stop _) => [H.note x i]
      | some (i,.next y B) => H.note x i :: log n y B

theorem chain (n : Nat) (x : S) (A : Tape α) :
    Chain T (H.time x) (H.held x) (H.log L n x A) := by
  induction n generalizing x A with
  | zero => exact .nil _ _
  | succ n ih =>
    rw [log]
    cases actual : first L A (C.queue x) with
    | none => exact .nil _ _
    | some p =>
      obtain ⟨i,v⟩ := p
      obtain ⟨e,mem,paid⟩ := chosen actual
      cases v with
      | stop y =>
        exact .add (H.age _ _ _ mem) (H.starts _ _ _ mem) (H.earlier _ _ _ mem)
          (fun _ => by simp) (.nil _ none)
      | next y B =>
        obtain ⟨state,ordinary⟩ := Offer.successor paid
        have time : H.time y=(H.note x i).hit := state ▸ H.clock _ _ _ mem ordinary _
        have owner : H.held y=(e.command.install L (e.incoming L A)).map Owner.kind := by
          rw [state,H.next _ _ _ mem ordinary]
        have good := ih y B
        rw [time] at good
        refine .add (H.age _ _ _ mem) (H.starts _ _ _ mem) (H.earlier _ _ _ mem) ?_ good
        rw [H.direction _ _ _ mem,owner]
        exact e.command.noHigh L _

theorem appears {n : Nat} {x : S} {A : Tape α} {i : I} {v : Answer α S}
    (hit : first L A (C.queue x)=some (i,v)) :
    H.note x i∈H.log L (n+1) x A := by
  rw [log,hit]
  cases v <;> simp

end Reporting
end GSH.Pay
