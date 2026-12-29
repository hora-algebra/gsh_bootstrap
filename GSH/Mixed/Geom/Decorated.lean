module

public import GSH.Mixed.Geom.Symbol

@[expose] public section

/-!
Read the ordered explicit operations at a letter coordinate,
preserving both presence and product. A missing operation differs
from an explicit operation with product the identity. The derived
break of §12.3 can be inserted as an extra .mark before this scan.
-/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider

abbrev Decorated (α M : Type) := α × Option M
variable {α M V D : Type} {d : Nat}

namespace Gap

def join (T : Action α M V) : Option M → Option M → Option M
  | none, t => t
  | s, none => s
  | some s, some t => some (T.mul s t)

def value (T : Action α M V) (s : Option M) : M := s.getD T.unit

@[simp] theorem empty_left (T : Action α M V) (s : Option M) :
    join T none s = s := by cases s <;> rfl

@[simp] theorem empty_right (T : Action α M V) (s : Option M) :
    join T s none = s := by cases s <;> rfl

@[simp] theorem empty_iff (T : Action α M V) (s t : Option M) :
    join T s t = none ↔ s = none ∧ t = none := by
  cases s <;> cases t <;> simp [join]

theorem associative {T : Action α M V} (h : Laws T) (r s t : Option M) :
    join T (join T r s) t = join T r (join T s t) := by
  cases r <;> cases s <;> cases t <;> simp [join,h.associative]

theorem value_join {T : Action α M V} (h : Laws T) (s t : Option M) :
    value T (join T s t) = T.mul (value T s) (value T t) := by
  cases s <;> cases t <;> simp [join,value,h.left,h.right]

end Gap

namespace Tape

def scan (T : Action α M V) (s : Option M) :
    Tape α M D d → Word (Decorated α M) × Option M
  | [] => ([],s)
  | .letter a :: t => ((a,s) :: (scan T none t).1, (scan T none t).2)
  | .input .. :: t => scan T s t
  | .output .. :: t => scan T s t
  | .stamp m :: t => scan T (Gap.join T s (some m)) t
  | .mark :: t => scan T (Gap.join T s (some T.unit)) t

def decorated (T : Action α M V) (t : Tape α M D d) : Word (Decorated α M) :=
  (scan T none t).1

def lastGap (T : Action α M V) (t : Tape α M D d) : Option M :=
  (scan T none t).2

theorem scan_append (T : Action α M V) (s : Option M) (u v : Tape α M D d) :
    scan T s (u++v) =
    let a := scan T s u
    let b := scan T a.2 v
    (a.1 ++ b.1,b.2) := by
  induction u generalizing s with
  | nil => simp [scan]
  | cons a u ih =>
    cases a with
    | letter x =>
      simp only [List.cons_append,scan]
      rw [ih none]
    | _ => simp only [List.cons_append,scan,ih]

theorem decorated_append (T : Action α M V) (u v : Tape α M D d) :
    decorated T (u++v) = decorated T u ++ (scan T (lastGap T u) v).1 := by
  unfold decorated lastGap
  rw [scan_append]

theorem lastGap_append (T : Action α M V) (u v : Tape α M D d) :
    lastGap T (u++v) = (scan T (lastGap T u) v).2 := by
  unfold lastGap
  rw [scan_append]

@[simp] theorem scan_letters (T : Action α M V) (s : Option M) (u : Tape α M D d) :
    (scan T s u).1.map Prod.fst = letters u := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih =>
    cases a <;> simp_all [letters,scan,List.filterMap_cons,Symbol.literal]

@[simp] theorem scan_length (T : Action α M V) (s : Option M) (u : Tape α M D d) :
    (scan T s u).1.length = (letters u).length := by
  rw [←scan_letters T s u,List.length_map]

@[simp] theorem decorated_letters (T : Action α M V) (u : Tape α M D d) :
    (decorated T u).map Prod.fst = letters u := scan_letters T none u

@[simp] theorem decorated_length (T : Action α M V) (u : Tape α M D d) :
    (decorated T u).length = (letters u).length := scan_length T none u

@[simp] theorem decorated_plain (T : Action α M V) (w : Word α) :
    decorated T (plain w : Tape α M D d) = w.map (fun a => (a,none)) := by
  induction w with
  | nil => rfl
  | cons a w ih => exact congrArg (List.cons (a,none)) ih

@[simp] theorem lastGap_plain (T : Action α M V) (w : Word α) :
    lastGap T (plain w : Tape α M D d) = none := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

def read (T : Action α M V) (tail : Option M) : Word (Decorated α M) → M
  | [] => Gap.value T tail
  | (a,s)::t => T.mul (Gap.value T s) (T.mul (T.prod [a]) (read T tail t))

theorem scan_prod {T : Action α M V} (h : Laws T) (s : Option M) (u : Tape α M D d) :
    read T (scan T s u).2 (scan T s u).1 = T.mul (Gap.value T s) (prod T u) := by
  induction u generalizing s with
  | nil => exact (h.right _).symm
  | cons x u ih =>
    cases x with
    | letter a =>
      simp only [scan,read,prod,Symbol.value,ih none]
      rw [show Gap.value T none=T.unit from rfl,h.left]
    | _ => simp only [scan,prod,Symbol.value,ih,Gap.value_join h,
        h.associative,show ∀ m, Gap.value T (some m)=m from fun _ => rfl,h.left]

theorem decorated_prod {T : Action α M V} (h : Laws T) (u : Tape α M D d) :
    read T (lastGap T u) (decorated T u) = prod T u := by
  rw [lastGap,decorated,scan_prod h]
  exact h.left _

end Tape
end GSH.Mixed.Geom

