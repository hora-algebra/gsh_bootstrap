module

public import GSH.Mixed.Entry
public import GSH.Mixed.Relabel

@[expose] public section

/-!
The concrete chronological engine. Only the segment up to and
including its first hard closing is read by the ordinary board.
Arrival times on that board are supplemented by the length in
ordered symbols at the end of each possible payment. The cache
stored at the start of an episode is a separate argument.
-/
set_option autoImplicit false
namespace GSH.Mixed.Hot
open GSH.Pay GSH.Avoider GSH.Mixed.Cold
open scoped Classical
noncomputable section

structure State (α M D P U : Type) (d : Nat) where
  origin : U
  unread : Wire α M D P d

structure Page (I K U V : Type) where
  ledger : Board I K U
  pos : I → Nat
  correction : I → V
  closing : V

structure Rules (α M D P U I K V : Type) (d : Nat) where
  limits : Limits
  fresh : U → Tape K
  load : U → Geom.Tape α M D d → Page I K U V
  /-- Called only on seals. On a right restart the reading
  of earlier history is fixed by the external assignment. -/
  reset : Fin (3*d+1) → Geom.Kind → D → P → U

variable {α M D P U I K V : Type} {d : Nat}

namespace State
variable (s : State α M D P U d)

def front : Wire α M D P d := (Geom.Tape.cutSeal s.unread).1
def rest : Wire α M D P d := (Geom.Tape.cutSeal s.unread).2

theorem combined : s.front++s.rest=s.unread := Geom.Tape.combined _

theorem length : s.front.length+s.rest.length=s.unread.length :=
  (List.length_append.symm.trans (congrArg List.length s.combined))

theorem part : s.front.length ≤ s.unread.length := by have := s.length; omega

theorem after {s : State α M D P U d} (closed : 0<Geom.Tape.seals s.unread) :
    s.rest.length<s.unread.length :=
  (Geom.Tape.suffix_lt closed).2

theorem all {s : State α M D P U d} (clear : Geom.Tape.seals s.unread=0) :
    s.front=s.unread ∧ s.rest=[] := by
  simp only [front,rest,Geom.Tape.noSeal clear,and_self]

end State

namespace Page
variable (B : Page I K U V)

def ends (i : I) := (B.ledger.action i).command.mode=Mode.terminalV

/-- On a terminal consume the closing symbol, otherwise stop
strictly before that closing. A bare end has no terminal. -/
def legal (x : Geom.Tape α M D d) (i : I) :=
  0<B.pos i ∧ B.pos i≤x.length ∧
    if B.ends i then B.pos i=x.length ∧ Geom.Tape.Through x
    else Geom.Tape.seals (x.take (B.pos i))=0

def board (x : Geom.Tape α M D d) : Board I K U :=
  { B.ledger with valid := fun i => B.ledger.valid i ∧ B.legal x i }

end Page

namespace Rules
variable (F : Rules α M D P U I K V d) (T : Action α M V)
variable (s : State α M D P U d)

def page := F.load s.origin s.front.bare
def board := (F.page s).board s.front.bare

def restart : U :=
  match s.front.getLast? with
  | some (.output i k u) => F.reset i k u.1 u.2
  | _ => s.origin

def past : State α M D P U d := ⟨F.restart s,s.rest⟩

def continuation : Cursor K (State α M D P U d) :=
  ⟨F.past s,F.fresh (F.restart s)⟩

def later (i : I) (u : U) : State α M D P U d :=
  if (F.page s).ends i then F.past s
  else ⟨u,s.unread.drop ((F.page s).pos i)⟩

def price (i : I) : Effect M V :=
  ⟨Geom.Tape.prod T (s.unread.take ((F.page s).pos i)),(F.page s).correction i⟩

def fallback : Exit K (State α M D P U d) M V :=
  ⟨⟨Geom.Tape.prod T s.front,(F.page s).closing⟩,
    if Geom.Tape.seals s.unread=0 then none else some (F.continuation s)⟩

def engine : Engine I K (State α M D P U d) M V where
  limits := F.limits
  board := fun s => (F.board s).rename (F.later s)
  wake := fun s => F.fresh s.origin
  paid := F.price T
  fallback := F.fallback T
  grade := fun s => s.unread.length
  remaining := fun s => Geom.Tape.prod T s.unread

theorem choice (a : Tape K) :
    (F.engine T).pick ⟨s,a⟩=
      (first F.limits a (F.board s).queue).map (GSH.Pay.push (F.later s)) :=
  (F.board s).rename_first F.limits a (F.later s)

end Rules
end
end GSH.Mixed.Hot
