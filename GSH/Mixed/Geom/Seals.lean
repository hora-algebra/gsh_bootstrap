module

public import GSH.Mixed.Geom.Symbol

@[expose] public section

/-!
A segment ends immediately after its first hard output.
Its external continuation data are kept in a separate list,
including at a last seal or a hard with only a left incidence.
-/
set_option autoImplicit false
namespace GSH.Mixed.Geom.Tape
open GSH.Avoider
variable {α M V D D' : Type} {d : Nat}

def cutSeal : Tape α M D d → Tape α M D d × Tape α M D d
  | [] => ([], [])
  | a :: t =>
    if a.isSeal then ([a], t) else (a :: (cutSeal t).1, (cutSeal t).2)

def Through (u : Tape α M D d) : Prop :=
  ∃ (s : Tape α M D d) (j : Fin (3*d+1)) (k : Kind) (x : D),
      u = s ++ [.output j k x] ∧ seals s = 0 ∧ k.hard

def assignment (t : Tape α M D d) : List D :=
  t.filterMap fun a => match a with
    | .output _ k x => if k.hard then some x else none
    | _ => none

@[simp] theorem seals_cons (a : Symbol α M D d) (t : Tape α M D d) :
    seals (a::t) = seals t + (if a.isSeal then 1 else 0) := by
  simp only [seals,List.countP_cons]

@[simp] theorem seals_nil : seals ([] : Tape α M D d) = 0 := rfl

@[simp] theorem assignment_append (u v : Tape α M D d) :
    assignment (u++v) = assignment u ++ assignment v := List.filterMap_append

@[simp] theorem assignment_len (t : Tape α M D d) : (assignment t).length = seals t := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    rw [seals_cons,←ih]
    cases a with
    | output j k x => cases h : k.hard <;> simp [assignment,Symbol.isSeal,h]
    | _ => simp [assignment,Symbol.isSeal]

@[simp] theorem assignment_map (f : D → D') (t : Tape α M D d) :
    assignment (mapPayload f t) = (assignment t).map f := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    unfold assignment mapPayload at *
    cases a with
    | output j k x =>
      cases h : k.hard <;> simp only [List.map_cons,Symbol.mapPayload,
        List.filterMap_cons,h,Bool.false_eq_true,↓reduceIte] <;> simp [ih]
    | _ => simp [Symbol.mapPayload,ih]

theorem combined (t : Tape α M D d) : (cutSeal t).1 ++ (cutSeal t).2 = t := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    cases h : a.isSeal <;> simp [cutSeal,h,ih]

theorem clear {u : Tape α M D d} (h : seals u = 0) (v : Tape α M D d) :
    cutSeal (u++v) = (u ++ (cutSeal v).1, (cutSeal v).2) := by
  induction u with
  | nil => simp
  | cons a t ih =>
    rw [seals_cons] at h
    cases he : a.isSeal with
    | true => simp [he] at h
    | false => simp [cutSeal,he,ih (by omega)]

theorem noSeal {t : Tape α M D d} (h : seals t=0) : cutSeal t = (t,[]) := by
  simpa [cutSeal] using clear h []

theorem Through.split {u : Tape α M D d} (h : Through u) (v : Tape α M D d) :
    cutSeal (u++v) = (u,v) := by
  obtain ⟨s,j,k,x,rfl,none,yes⟩ := h
  rw [List.append_assoc,clear none]
  simp [cutSeal,Symbol.isSeal,yes]

theorem Through.count {u : Tape α M D d} (h : Through u) :
    seals u = 1 := by
  obtain ⟨s,j,k,x,rfl,none,yes⟩ := h
  simp [none,Symbol.isSeal,yes]

theorem through_or_clear (t : Tape α M D d) :
    Through (cutSeal t).1 ∨ seals t=0 := by
  induction t with
  | nil => exact .inr rfl
  | cons a t ih =>
    cases he : a.isSeal with
    | true =>
      left
      rw [cutSeal,ite_eq_left he]
      cases a with
      | output j k x => exact ⟨[],j,k,x,rfl,rfl,he⟩
      | _ => contradiction
    | false =>
      rw [cutSeal,ite_eq_right (by simp [he])]
      rcases ih with yes | none
      · obtain ⟨s,j,k,x,eq,n,y⟩ := yes
        exact .inl ⟨a::s,j,k,x,by simp [eq],by simp [he,n],y⟩
      · exact .inr (by simp [he,none])

theorem through {t : Tape α M D d} (h : 0<seals t) : Through (cutSeal t).1 :=
  (through_or_clear t).resolve_right (Nat.ne_of_gt h)

theorem suffix_lt {t : Tape α M D d} (h : 0<seals t) :
    seals (cutSeal t).2 < seals t ∧ (cutSeal t).2.length < t.length := by
  have eq := congrArg seals (combined t)
  rw [seals_append,(through h).count] at eq
  have le := congrArg List.length (combined t)
  obtain ⟨s,j,k,x,p,_⟩ := through h
  rw [p,List.length_append,List.length_append,List.length_singleton] at le
  omega

theorem split_prod {T : Action α M V} (laws : Laws T) (t : Tape α M D d) :
    T.mul (prod T (cutSeal t).1) (prod T (cutSeal t).2) = prod T t := by
  rw [←prod_append laws,combined]

end GSH.Mixed.Geom.Tape

