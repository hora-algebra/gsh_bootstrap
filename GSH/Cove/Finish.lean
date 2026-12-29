module

public import GSH.Cove.Isolation

@[expose] public section

/-!
The preceding mate test needs only the active closing
in the last 3d coordinates. Its original input can be far
outside the common interval.
-/
set_option autoImplicit false
namespace GSH.Fixture
noncomputable section
open Classical Mixed Mixed.PacketSpec Mixed.Cold
namespace Cove

open Geom Avoider Incidence
variable {A M V Aux : Type} {p : Param} {U : Beacon.Tables p} {n b d L : Nat}
    {D : Beacon.Ports U n} {T : Action A M V}

open Geom.Tape
variable {a a' c c' z z' : PortRef A M V D b Aux d}
    {u v w x t y r t' : Program A M V D b Aux d}
    {f g : Frame A M (Record D M V b Aux) d}

variable {i j : Nat}

theorem completed (yes : a.Known L t) :
    ∃ v, Finished t a.output a.kind a.data.val.endTrim a.saved v := by
  obtain ⟨u,f,v,h,i,j,m⟩ := yes
  refine ⟨v,?_⟩
  unfold PortRef.kind PortRef.saved
  rw [←m,←j]
  exact finish_here h.text

theorem recorded (wf : WellFormed L t)
    (seen : Finished t (i:Int) a.kind a.data.val.endTrim a.saved v)
    (active : a.kind≠.passive) :
    ∃ c, c.Known L t ∧ c.output=i ∧ West a c := by
  obtain ⟨s⟩ := seen.display wf
  have h : s.frame.kind≠.passive := s.kind ▸ active
  refine ⟨name s.pre s.frame,known h s.valid s.eq,?_,
    ⟨congrArg Kind.left s.kind,congrArg Kind.right s.kind,s.trim,congrArg Record.y s.data⟩⟩
  change headAt s.pre + s.frame.writing.length=i
  have l := s.place
  unfold headAt width at *
  omega

def Behind (L : Nat) (t t' : Program A M V D b Aux d) (i j : Nat) :=
  ∀ ⦃z : PortRef A M V D b Aux d⦄, z.Known L t' →
    z.output≤j → j≤z.output+3*d →
    ∃ z', z'.Known L t ∧ z'.output+j=z.output+i ∧ West z z'

theorem lone_right (past : Behind (L:=L) t t' c.input c'.input)
    (same : East c c') (old : c.Alone L t) (yes : c'.Known L t')
    (right : c.kind.right) : c'.Alone L t' := by
  apply alone _ (by rw [←same.kind];exact right)
  refine ⟨yes,?_⟩
  rintro ⟨z,h⟩
  obtain ⟨a,k,eq,m⟩ := past h.1 h.positions.1 h.positions.2
  exact old.1.2 ⟨a,mate_move m same.symm k old.1.1 eq.symm h⟩

end Cove
end
end GSH.Fixture

