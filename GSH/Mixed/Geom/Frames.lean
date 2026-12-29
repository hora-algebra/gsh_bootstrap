module

public import GSH.Mixed.Geom.Seals

@[expose] public section

/-!
Ordered disjoint-port syntax. A frame consists of a header,
zero-width operations, a literal power and its closing record.
The frame length and the displayed copies need not live in the
finite alphabet. A seal only occurs at a frame boundary.
-/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period

variable {α M V D D' : Type} {d L : Nat}

structure Frame (α M D : Type) (d : Nat) where
  q : Fin (d+1)
  phase : Fin d → α
  startTrim : Fin (3*d+1)
  endTrim : Fin (3*d+1)
  initial : Option M
  extra : Bool
  copies : Nat
  terminal : Option M
  kind : Kind
  payload : D

namespace Frame

def block (a : Frame α M D d) := (List.ofFn a.phase).take a.q

def writing (a : Frame α M D d) := power a.block a.copies

def opening (a : Frame α M D d) : Symbol α M D d :=
  .input a.q a.phase a.startTrim

def closing (a : Frame α M D d) : Symbol α M D d :=
  .output a.endTrim a.kind a.payload

def place : Option M → Tape α M D d
  | none => []
  | some m => [.stamp m]

def before (a : Frame α M D d) : Tape α M D d :=
  [a.opening] ++ (if a.extra then [.mark] else []) ++ place a.initial

def interior (a : Frame α M D d) : Tape α M D d :=
  a.before ++ Tape.plain a.writing ++ place a.terminal

def emit (a : Frame α M D d) : Tape α M D d :=
  a.interior ++ [a.closing]

def mapPayload (f : D → D') (a : Frame α M D d) : Frame α M D' d :=
  { a with payload := f a.payload }

structure Admissible (L : Nat) (a : Frame α M D d) : Prop where
  positive : 0<a.q.val
  primitive : ∃ f : Line α, Least a.q.val f ∧ ∀ i : Fin d, f i.val = a.phase i
  starts : a.q.val ∣ a.startTrim.val
  ends : a.q.val ∣ a.endTrim.val
  single : a.initial = none ∨ a.terminal = none
  active : a.kind ≠ .passive →
    L ≤ a.copies*a.q.val ∧ a.initial = none ∧ a.extra=false ∧ a.terminal = none

variable (a : Frame α M D d)

@[simp] theorem block_length : a.block.length = a.q.val := by
  simp only [block,List.length_take,List.length_ofFn]
  exact Nat.min_eq_left (Nat.le_of_lt_succ a.q.isLt)

theorem power_length (w : Word α) (n : Nat) : (power w n).length = n*w.length := by
  induction n <;> simp_all [power,Nat.succ_mul]

@[simp] theorem writing_length : a.writing.length = a.copies*a.q.val := by
  rw [writing,power_length,block_length]

@[simp] theorem letters_place (m : Option M) : Tape.letters (place m : Tape α M D d) = [] := by
  cases m <;> rfl

@[simp] theorem seals_place (m : Option M) : Tape.seals (place m : Tape α M D d) = 0 := by
  cases m <;> rfl

@[simp] theorem letters_before : Tape.letters a.before = [] := by
  unfold before
  split <;> simp only [Tape.letters_append,letters_place] <;> rfl

@[simp] theorem seals_before : Tape.seals a.before = 0 := by
  unfold before
  split <;> simp only [Tape.seals_append,seals_place] <;> rfl

@[simp] theorem letters_interior : Tape.letters a.interior = a.writing := by
  simp [interior]

@[simp] theorem seals_interior : Tape.seals a.interior = 0 := by
  simp [interior]

@[simp] theorem letters_emit : Tape.letters a.emit = a.writing := by
  simp only [emit,Tape.letters_append,letters_interior,
    show Tape.letters [a.closing]=[] from rfl,List.append_nil]

@[simp] theorem seals_emit : Tape.seals a.emit = if a.kind.hard then 1 else 0 := by
  simp [emit,closing,Symbol.isSeal] <;> rfl

theorem through (hard : a.kind.hard) : Tape.Through a.emit :=
  ⟨a.interior,a.endTrim,a.kind,a.payload,rfl,a.seals_interior,hard⟩

theorem Admissible.pure {a : Frame α M D d} (h : a.Admissible L) (active : a.kind ≠ .passive) :
    L ≤ a.writing.length ∧ a.emit = [a.opening] ++ Tape.plain a.writing ++ [a.closing] := by
  obtain ⟨large,s,z,t⟩ := h.active active
  exact ⟨by simpa, by simp [emit,interior,before,s,z,t,place]⟩

@[simp] theorem map_place (f : D → D') (m : Option M) :
    Tape.mapPayload f (place m : Tape α M D d) = place m := by
  cases m <;> rfl

@[simp] theorem map_plain (f : D → D') (w : Word α) :
    Tape.mapPayload f (Tape.plain w : Tape α M D d) = Tape.plain w := by
  simp [Tape.mapPayload,Tape.plain,Function.comp_def,Symbol.mapPayload]

@[simp] theorem map_emit (f : D → D') :
    Tape.mapPayload f a.emit = (a.mapPayload f).emit := by
  simp only [emit,interior,before,Tape.mapPayload_append,map_place,map_plain]
  unfold mapPayload
  split <;> rfl

theorem Admissible.map {a : Frame α M D d} (h : a.Admissible L) (f : D → D') :
    (a.mapPayload f).Admissible L :=
  ⟨h.positive,h.primitive,h.starts,h.ends,h.single,h.active⟩

theorem Admissible.shorter {a : Frame α M D d} {L' : Nat} (h : a.Admissible L)
    (s : L' ≤ L) : a.Admissible L' :=
  ⟨h.positive,h.primitive,h.starts,h.ends,h.single,
    fun k => ⟨Nat.le_trans s (h.active k).1,(h.active k).2⟩⟩

end Frame
end GSH.Mixed.Geom
