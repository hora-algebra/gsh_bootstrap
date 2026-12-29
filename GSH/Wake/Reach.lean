module

public import GSH.Wake.Gates

@[expose] public section

/-!
A partial reading over complete frames always has a
single-segment witness. Concluding at an output restores
the sharper end-displacement bound.
-/
set_option autoImplicit false
namespace GSH.Fixture
noncomputable section
open Classical Mixed Mixed.Geom Mixed.Cold Avoider
variable {A M V D I P : Type} {d L : Nat}
    {T : Action A M V} {q : Inquiry (Symbol A M D d) I V}
    {c : q.Reader} {z : c.Display} {u : Wire A M D P d}
    {v : Geom.Tape A M D d} {f : Geom.Frame A M (D × P) d}
    {i : Fin (3*d+1)}

namespace Wake


theorem Supported.clear (h : Supported L c z) (T : Action A M V)
    (H : Interface c P) (ok : Tape.WellFormed L u) (none : Tape.seals u=0) :
    Supported L c (H.walk T z u) := by
  obtain ⟨w,h,e⟩ := h
  refine ⟨w++u.bare,h.next ⟨ok.map Prod.fst,by simpa using none⟩,?_⟩
  rw [H.plain T z none,c.control,←e,c.C.run_act]

theorem Supported.frame (h : Supported L c z) (T : Action A M V) (a : Request c P)
    (ok : f.Admissible L) :
    Ready L c f.endTrim ((port L c a).gate.walk T z f.emit) := by
  by_cases hard : f.kind.hard
  · have hit := (port L c a).accepted f.endTrim f.kind f.payload.1 f.payload.2
    refine ⟨_,hit,?_⟩
    rw [Frame.emit,Frame.closing,(port L c a).gate.sealed T z f.seals_interior hard]
    exact (port L c a).reinstated _ _ _ _
  obtain ⟨w,h,e⟩ := h
  have soft : f.kind.hard=false := Bool.eq_false_iff.mpr hard
  refine ⟨_,complete w h (f.mapPayload Prod.fst) (ok.map _) soft,?_⟩
  rw [(port L c a).gate.plain T z (by simp [soft] : Tape.seals f.emit=0),
    c.control,←e,Wire.bare,Frame.map_emit,c.C.run_act]

theorem Supported.walk (h : Supported L c z) (T : Action A M V) (a : Request c P)
    (ok : Tape.WellFormed L u) :
    Supported L c ((port L c a).gate.walk T z u) := by
  induction ok generalizing z with
  | nil => exact h
  | letter x _ ih =>
    exact ih (h.clear T (port L c a).gate
      (show Tape.WellFormed L ([.letter x] : Wire A M D P d) from .letter _ .nil) rfl)
  | frame ok _ ih =>
    rw [Interface.walk_append]
    exact ih (h.frame T a ok).supported

end Wake
end
end GSH.Fixture

