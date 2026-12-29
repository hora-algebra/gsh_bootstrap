module

public import GSH.Mixed.Geom.Decorated
public import GSH.Mixed.Geom.Occurrences
public import GSH.Mixed.Core.Key

@[expose] public section

/-!
The geometry alphabet is observed at ordinary letters. At the
true end we use a formal marked letter, ensuring that an unmarked
period never continues through the end. The suffix of an active
frame is entirely unmarked, except possibly the first letter after
its opening, which may follow a stamp from a preceding frame.
-/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.High GSH.Mix.Period GSH.Avoider
open scoped Classical
noncomputable section

variable {α M V D : Type} {d L : Nat}
  {t u v r : Tape α M D d} {x z : Int} {k : Kind} {j : Fin (3*d+1)} {y : D}
  {p i n m : Nat} {T : Action α M V} {a : α}

def Unmarked (f : Nat → Decorated α M) (l r : Nat) : Prop :=
  ∀ i, l ≤ i → i < r → (f i).2 = none

theorem Unmarked.inside {f : Nat → Decorated α M} {l r i j : Nat}
    (h : Unmarked f l r) (lo : l ≤ i) (hi : j ≤ r) : Unmarked f i j :=
  fun _ x y => h _ (Nat.le_trans lo x) (Nat.lt_of_lt_of_le y hi)

namespace Frame
variable {f : Frame α M D d}

theorem Admissible.literal (h : f.Admissible L) :
    ∃ z : Line α, Least f.q.val z ∧ f.writing = cut z 0 ((f.writing.length:Int)) := by
  obtain ⟨z,least,eq⟩ := h.primitive
  have block : f.block = cut z 0 (0+f.q.val) := by
    apply List.ext_getElem
    · rw [block_length,cut_len]; omega
    intro i l _
    unfold Frame.block
    erw [List.getElem_take,List.getElem_ofFn,cut_get,Int.zero_add]
    exact (eq _).symm
  refine ⟨z,least,?_⟩
  rw [writing_length,Int.natCast_mul]
  change power _ _ = _
  rw [block,←cut_power least.2.1 least.1,Int.zero_add]

theorem Admissible.periodic (h : f.Admissible L) (a : α) :
    GSH.Sites.Per (fun n => line a f.writing n) 0 f.writing.length f.q.val := by
  obtain ⟨z,least,e⟩ := h.literal
  intro i _ hi
  have rel {j : Nat} (small : j<f.writing.length) :
      line a f.writing j = z j := by
    have known := line_cut a z 0 (f.writing.length:Int) j (by omega) (by omega)
    rw [←e] at known
    simpa only [shift,Int.zero_add] using known
  dsimp only
  rw [rel hi,rel (by omega),Int.natCast_add,least.2.1]

end Frame

namespace Tape

def base (T : Action α M V) (a : α) (t : Tape α M D d) (i : Nat) : Decorated α M :=
  ((decorated T t)[i]?).getD (a,some T.unit)

theorem base_end (h : (letters t).length ≤ i) : base T a t i = (a,some T.unit) := by
  unfold base
  rw [List.getElem?_eq_none (by rw [decorated_length]; exact h)]
  rfl

theorem scan_plain_after (T : Action α M V) (z : Option M) (w : Word α)
    (hi : 0 < i) (lo : i < w.length) :
    (scan T z (plain w : Tape α M D d)).1[i]? = some (line a w i,none) := by
  cases w with
  | nil => contradiction
  | cons c w =>
    cases i with
    | zero => contradiction
    | succ i =>
      change ((c,z)::decorated T (plain w : Tape α M D d))[i+1]? = _
      have l : i < w.length := by simpa using lo
      rw [List.getElem?_cons_succ,decorated_plain,List.getElem?_map,List.getElem?_eq_getElem l]
      simp [line,List.getElem?_eq_getElem l]

theorem base_plain (T : Action α M V) (a : α) (u v : Tape α M D d) (w : Word α)
    (l : (letters u).length < i) (h : i < (letters u).length + w.length) :
    base T a (u++plain w++v) i =
      (line a w ((i-(letters u).length : Nat):Int),none) := by
  unfold base
  rw [decorated_append,List.getElem?_append_left (by simp; omega)]
  rw [decorated_append,List.getElem?_append_right (by simp; omega),
    decorated_length,scan_plain_after (a:=a) _ _ _ (by omega) (by omega)]
  rfl

theorem base_frame {f : Frame α M D d} (h : f.Admissible L) (act : f.kind≠.passive)
    (l : (letters u).length < i) (hi : i < (letters u).length + f.writing.length) :
    base T a (u++f.emit++v) i =
      (line a f.writing ((i-(letters u).length : Nat):Int),none) := by
  rw [(h.pure act).2]
  rw [←List.append_assoc u,←List.append_assoc u,List.append_assoc _ [f.closing]]
  have eq : (letters (u++[f.opening])).length=(letters u).length := by
    simp [letters,Frame.opening,Symbol.literal]
  rw [base_plain T a _ _ _ (by omega) (by omega),eq]

end Tape
end
end GSH.Mixed.Geom
