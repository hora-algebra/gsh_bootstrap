module

public import GSH.Ashore.Restored

@[expose] public section

/-!
A hard closing reads the external control on the final output,
and leaves exactly the unconsumed tape in the new state.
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

variable {U K : Type} (F : Hot.Rules A M D P U I K V d)
    (s : Hot.State A M D P U d)

theorem closed (left : Wire A M D P d) (last : s.front=left++f.emit) :
    F.restart s=F.reset f.endTrim f.kind f.payload.1 f.payload.2 := by
  rw [Hot.Rules.restart,last,Geom.Frame.emit,←List.append_assoc,Geom.Frame.closing]
  simp

theorem excerpt (left : Wire A M D P d) (start : s.unread=left++f.emit++u)
    (clear : Tape.seals left=0) (hard : f.kind.hard) :
    s.front=left++f.emit ∧ s.rest=u := by
  unfold Hot.State.front Hot.State.rest
  rw [start,List.append_assoc,Tape.clear clear,(f.through hard).split]
  exact ⟨rfl,rfl⟩

end Wake
end
end GSH.Fixture

