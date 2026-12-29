module

public import GSH.Mixed.Geom.Frames

@[expose] public section

/-! Well-formed tapes split at hard outputs into complete frames. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom.Tape
open GSH.Avoider
variable {α M D D' : Type} {d L L' : Nat}

inductive WellFormed (L : Nat) : Tape α M D d → Prop where
  | nil : WellFormed L []
  | letter (a : α) {t : Tape α M D d} :
    WellFormed L t → WellFormed L (.letter a :: t)
  | frame {f : Frame α M D d} {t : Tape α M D d} :
    f.Admissible L → WellFormed L t → WellFormed L (f.emit ++ t)

namespace WellFormed
variable {u v : Tape α M D d}

theorem append (a : WellFormed L u) (b : WellFormed L v) : WellFormed L (u++v) := by
  induction a with
  | nil => simpa
  | letter c _ ih => exact .letter c ih
  | frame h _ ih => rw [List.append_assoc]; exact .frame h ih

theorem plain (w : Word α) : WellFormed L (Tape.plain w : Tape α M D d) := by
  induction w with
  | nil => exact .nil
  | cons c _ ih => exact .letter c ih

theorem emit {f : Frame α M D d} (h : f.Admissible L) : WellFormed L f.emit := by
  simpa only [List.append_nil] using frame h nil

theorem map (a : WellFormed L u) (f : D → D') : WellFormed L (mapPayload f u) := by
  induction a with
  | nil => exact .nil
  | letter c _ ih => exact .letter c ih
  | frame h _ ih =>
    rw [mapPayload_append,Frame.map_emit]
    exact .frame (h.map f) ih

theorem shorter (a : WellFormed L u) (s : L' ≤ L) : WellFormed L' u := by
  induction a with
  | nil => exact .nil
  | letter c _ ih => exact .letter c ih
  | frame h _ ih => exact .frame (h.shorter s) ih

theorem split (a : WellFormed L u) :
    WellFormed L (cutSeal u).1 ∧ WellFormed L (cutSeal u).2 := by
  induction a with
  | nil => exact ⟨nil,nil⟩
  | letter c _ ih => exact ⟨.letter c ih.1,ih.2⟩
  | @frame f t h b ih =>
    by_cases hard : f.kind.hard
    · rw [(f.through hard).split]
      exact ⟨emit h,b⟩
    · rw [clear (show seals f.emit = 0 by rw [Frame.seals_emit,ite_eq_right hard])]
      exact ⟨.frame h ih.1,ih.2⟩

theorem through_prefix (a : WellFormed L (u++v)) (h : Through u) :
    WellFormed L u ∧ WellFormed L v := by
  have x := a.split
  rw [h.split] at x
  exact x

end WellFormed
end GSH.Mixed.Geom.Tape
