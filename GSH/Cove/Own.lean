module

public import GSH.Cove.Retain

@[expose] public section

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


theorem lift_u (large : 3*d<L) (wf : WellFormed L v)
    (old : ActiveFrame L t u f v)
    (newer : ActiveFrame L t' w g (cutSeal v).1)
    (same : West (name u f) (name w g)) (left : (name u f).kind.left)
    (hit : (name u f).Own c L t) :
    ((name u f).Alone L t ∧ c=name u f ∧ (name w g).Alone L t') ∨
      ∃ c', (name w g).Mate c' L t' ∧ c'.data=c.data ∧
      (name u f).output+c'.input=(name w g).output+c.input ∧
      (name u f).output+c'.output=(name w g).output+c.output := by
  rcases hit with ⟨solo,rfl⟩ | pair
  · have old' : ActiveFrame L t u f ((cutSeal v).1++(cutSeal v).2) := by rwa [combined]
    exact .inl ⟨solo,rfl,lone_left (by omega) old' newer same left solo⟩
  exact .inr (kept large wf old newer same pair)

end Cove
end
end GSH.Fixture

