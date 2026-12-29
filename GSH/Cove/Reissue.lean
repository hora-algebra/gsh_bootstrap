module

public import GSH.Cove.Own

@[expose] public section

/-!
A hard left-only credit can start a new history with zero
claim. Its geometric partner, if any, is kept through the
first seal of the real continuation. No coordinates in the
incoming history are used to define the replacement.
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


def template (f : Frame A M (Record D M V b Aux) d) : Cinder.Slip A M V D b d Aux :=
  ⟨(f.q,f.phase),f.endTrim,f.payload⟩

theorem proper (ok : f.Admissible L) : (template f).Proper :=
  ⟨ok.positive,ok.primitive,ok.ends⟩

variable (T : Action A M V) (L : Nat)
abbrev renew (f : Frame A M (Record D M V b Aux) d) := (template f).frame T L
abbrev restart (f : Frame A M (Record D M V b Aux) d) := name [] (renew T L f)
abbrev play (f : Frame A M (Record D M V b Aux) d)
    (v : Program A M V D b Aux d) := (template f).script T L ++ (cutSeal v).1

variable {T L}

theorem new_valid (ok : f.Admissible L) (wf : WellFormed L v) :
    Segment L (play T L f v) :=
  ((template f).legal T L (proper ok)).1.extend (front_segment wf)

theorem new_frame (ok : f.Admissible L) :
    ActiveFrame L (play T L f v) [] (renew T L f) (cutSeal v).1 :=
  ⟨rfl,(by intro h; cases h),(template f).admissible T L (proper ok)⟩

theorem new_match (left : f.kind.left) (no : f.kind.right=false) :
    West (name u f) (restart T L f) :=
  ⟨left,no,rfl,rfl⟩

theorem new_own (large : 3*d<L) (wf : WellFormed L v)
    (old : ActiveFrame L t u f v)
    (left : f.kind.left) (no : f.kind.right=false)
    (hit : (name u f).Own c L t) :
    ((name u f).Alone L t ∧ c=name u f ∧ (restart T L f).Alone L (play T L f v)) ∨
      ∃ c', (restart T L f).Mate c' L (play T L f v) ∧ c'.data=c.data ∧
      (name u f).output+c'.input=(restart T L f).output+c.input ∧
      (name u f).output+c'.output=(restart T L f).output+c.output :=
  lift_u large wf old (new_frame old.valid) (new_match left no) left hit

end Cove
end
end GSH.Fixture

