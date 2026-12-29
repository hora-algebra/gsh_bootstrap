module

public import GSH.Mixed.Target
public import GSH.Fields

@[expose] public section

/-!
The fixed projected alphabet of §27.1, independent of the late
period and of the type of externally assigned post-seal controls.
Every emitted item has an ordered position in a list, even when
many items have the same letter coordinate.
-/

set_option autoImplicit false
namespace GSH.Mixed.Geom

open GSH.Avoider

inductive Kind where
  | passive | softLeft | softRight | softBoth | hardLeft | hardRight | hardBoth
  deriving DecidableEq, Repr

namespace Kind
def hard : Kind → Bool
  | hardLeft | hardRight | hardBoth => true
  | _ => false

def left : Kind → Bool
  | softLeft | softBoth | hardLeft | hardBoth => true
  | _ => false

def right : Kind → Bool
  | softRight | softBoth | hardRight | hardBoth => true
  | _ => false

theorem sides (k : Kind) : k ≠ passive ↔ k.left ∨ k.right := by
  cases k <;> decide

theorem active {k : Kind} (h : k.hard) : k ≠ passive := by
  intro eq
  subst k
  contradiction

theorem listed : Listed Kind := by
  refine ⟨[passive,softLeft,softRight,softBoth,hardLeft,hardRight,hardBoth],?_⟩
  intro k
  cases k <;> decide
end Kind

/-- The input phase is the first d letters starting at the
aligned input. Its initial q letters are the repeated block.
Trims are in letter units on both delimiters. An explicit
identity presence operation uses mark. The second, derived
presence question is not emitted as an operation. -/
inductive Symbol (α M D : Type) (d : Nat) where
  | letter (a : α)
  | input (q : Fin (d+1)) (phase : Fin d → α) (trim : Fin (3*d+1))
  | stamp (m : M)
  | mark
  | output (trim : Fin (3*d+1)) (kind : Kind) (payload : D)

abbrev Tape (α M D : Type) (d : Nat) := List (Symbol α M D d)

variable {α M V D D' : Type} {d : Nat}

namespace Symbol

def value (T : Action α M V) : Symbol α M D d → M
  | letter a => T.prod [a]
  | stamp m => m
  | _ => T.unit

def literal : Symbol α M D d → Option α
  | letter a => some a
  | _ => none

def isSeal : Symbol α M D d → Bool
  | output _ k _ => k.hard
  | _ => false

def closed : Symbol α M D d → Bool
  | output .. => true
  | _ => false

def mapPayload (f : D → D') : Symbol α M D d → Symbol α M D' d
  | letter a => letter a
  | input q p i => input q p i
  | stamp m => stamp m
  | mark => mark
  | output j k u => output j k (f u)

theorem listed (d : Nat) (a : α) (ha : Listed α) (hm : Listed M) (hd : Listed D) :
    Listed (Symbol α M D d) := by
  obtain ⟨ins,hi⟩ := (Listed.fin (d+1)).prod
    (((Listed.fin d).arrows ha a).prod (Listed.fin (3*d+1)))
  obtain ⟨outs,ho⟩ := (Listed.fin (3*d+1)).prod (Kind.listed.prod hd)
  obtain ⟨letters,hl⟩ := ha
  obtain ⟨stamps,hs⟩ := hm
  refine ⟨mark :: (letters.map letter ++ stamps.map stamp ++
    ins.map (fun z => input z.1 z.2.1 z.2.2) ++
    outs.map (fun z => output z.1 z.2.1 z.2.2)),?_⟩
  intro x
  cases x with
  | letter a => simp [hl]
  | input q p i =>
    have hx : input q p i ∈ ins.map (fun z => input z.1 z.2.1 z.2.2 : _ →
        Symbol α M D d) := List.mem_map.mpr ⟨(q,p,i),hi _,rfl⟩
    simp only [List.mem_cons,List.mem_append]
    exact Or.inr (Or.inl (Or.inr hx))
  | stamp m => simp [hs]
  | mark => simp
  | output i k u =>
    have hx : output i k u ∈ outs.map (fun z => output z.1 z.2.1 z.2.2 : _ →
        Symbol α M D d) := List.mem_map.mpr ⟨(i,k,u),ho _,rfl⟩
    simp only [List.mem_cons,List.mem_append]
    exact Or.inr (Or.inr hx)

end Symbol


namespace Tape

def plain (w : Word α) : Tape α M D d := w.map Symbol.letter

def letters (t : Tape α M D d) : Word α := t.filterMap Symbol.literal

def prod (T : Action α M V) : Tape α M D d → M
  | [] => T.unit
  | a :: t => T.mul (a.value T) (prod T t)

def seals (t : Tape α M D d) : Nat := t.countP Symbol.isSeal

def mapPayload (f : D → D') (t : Tape α M D d) : Tape α M D' d :=
  t.map (Symbol.mapPayload f)

@[simp] theorem plain_append (u v : Word α) :
    (plain (u ++ v) : Tape α M D d) = plain u ++ plain v := by
  simp [plain]

@[simp] theorem letters_append (u v : Tape α M D d) :
    letters (u ++ v) = letters u ++ letters v := List.filterMap_append

@[simp] theorem letters_plain (w : Word α) :
    letters (plain w : Tape α M D d) = w := by
  induction w <;> simp_all [plain,letters,Symbol.literal]

@[simp] theorem seals_append (u v : Tape α M D d) :
    seals (u ++ v) = seals u + seals v := List.countP_append

@[simp] theorem seals_plain (w : Word α) :
    seals (plain w : Tape α M D d) = 0 := by
  induction w <;> simp_all [seals,plain,Symbol.isSeal]

@[simp] theorem mapPayload_append (f : D → D') (u v : Tape α M D d) :
    mapPayload f (u ++ v) = mapPayload f u ++ mapPayload f v := List.map_append

@[simp] theorem mapPayload_letters (f : D → D') (u : Tape α M D d) :
    letters (mapPayload f u) = letters u := by
  induction u with
  | nil => rfl
  | cons a t ih =>
    simp only [mapPayload, letters, List.map_cons] at ih ⊢
    cases a <;> simp only [Symbol.mapPayload, List.filterMap_cons, Symbol.literal, ih]

@[simp] theorem mapPayload_seals (f : D → D') (u : Tape α M D d) :
    seals (mapPayload f u) = seals u := by
  induction u with
  | nil => rfl
  | cons a t ih =>
    cases a <;> simp_all [mapPayload,seals,List.countP_cons,Symbol.mapPayload,Symbol.isSeal] <;> rfl

@[simp] theorem mapPayload_prod (T : Action α M V) (f : D → D') (u : Tape α M D d) :
    prod T (mapPayload f u) = prod T u := by
  induction u with
  | nil => rfl
  | cons a t ih =>
    cases a <;> simp_all [mapPayload,prod,Symbol.mapPayload,Symbol.value]

variable {T : Action α M V}

theorem prod_append (h : Laws T) (u v : Tape α M D d) :
    prod T (u ++ v) = T.mul (prod T u) (prod T v) := by
  induction u with
  | nil => simp [prod,h.left]
  | cons a t ih => simp [prod,ih,h.associative]

theorem prod_single (h : Laws T) (a : Symbol α M D d) :
    prod T [a] = a.value T := h.right _

theorem prod_plain (T : Action α M V) (w : Word α) :
    prod T (plain w : Tape α M D d) = T.prod w := by
  induction w with
  | nil => exact T.nil.symm
  | cons a t ih =>
    change T.mul (T.prod [a]) (prod T (plain t : Tape α M D d)) = _
    rw [ih,←T.append]
    rfl

end Tape
end GSH.Mixed.Geom

