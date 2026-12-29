module

public import GSH.EqualEnd.Soft

@[expose] public section

/-!
Everything is first related on the full literal continuation.
Restricting to the next seal preserves a usable U as soon
as its first site is reached before that seal.
-/
set_option autoImplicit false
namespace GSH.Fixture
noncomputable section
open Classical Mixed Mixed.PacketSpec Mixed.Cold
namespace EqualEnd
open Cove

open Geom Avoider Incidence
variable {A M V Aux : Type} {p : Param} {U : Beacon.Tables p} {n b d L : Nat}
    {D : Beacon.Ports U n} {T : Action A M V}

open Geom.Tape
open GSH.Dispatch GSH.Recall
variable {g : RawScale} {s : GSH.Sites.Scale} {R : Raw A g} {C : Code A M}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {E I : Type} {K : Dispatch.Service T p}
    {P : Pinning.Config E K.n K.τ}
    {S : Station K P} {num step : Int}
    {reg : Pilot.Registry I num S.F.N}
    {u v x t y r t' : Incidence.Program A M V D b Aux g.d}
    {a z c : PortRef A M V D b Aux g.d}
    {f : Frame A M (Record D M V b Aux) g.d}

variable {r₀ : Incidence.Program A M V D b Aux g.d}
    {f' : Frame A M (Record D M V b Aux) g.d}
    {i j h h' : Nat}

variable {o : Dispatch.Out p M V}


theorem closed (fin : F.Final) (e : Receipt F S t a o)
    (wf : WellFormed L t') (past : SamePast t t' (F.uFirst S t a.output)) :
    Receipt F S t' a o ∧ F.uFirst S t a.output=F.uFirst S t' a.output := by
  have live := fin.available wf past.lengths.2
    (F.same_site e.ready.1 wf past (F.u_site S e.ready))
  have signal : F.Announced S t t' a.output := ⟨e.ready,wf,past,live⟩
  have seen := e.known.from_past past (F.u_strict S e.ready)
  exact ⟨⟨seen,e.margin,signal.same.symm.trans e.paid,signal.ready⟩,signal.first⟩

theorem cut (T : Action A M V) (L : Nat)
    (f : Frame A M (Record D M V b Aux) g.d)
    (v : Incidence.Program A M V D b Aux g.d) :
    SamePast (full T L f v) (play T L f v)
      ((restart T L f).output+headAt (cutSeal v).1) := by
  refine ⟨play T L f v,(cutSeal v).2,[],?_,(List.append_nil _).symm,?_⟩
  · unfold full play
    rw [List.append_assoc,combined]
  change _≤headAt (play T L f v)
  rw [play,head_advance]
  have e : headAt ((template f).script T L)=(restart T L f).output := width_advance [] _
  rw [e] ; exact Nat.le_refl _

theorem retained (last : Boundary.AtLast F) (fin : F.Final)
    (e : Receipt F S t (name u f) o) (yes : ActiveFrame L t u f v) (wf : WellFormed L v)
    (toSeal : F.uFirst S t (name u f).output≤(name u f).output+headAt (cutSeal v).1) :
    let z := restart T L f
    Receipt F S (play T L f v) z o ∧
      F.uFirst S t (name u f).output+z.output=
        F.uFirst S (play T L f v) z.output+(name u f).output := by
  intro z
  obtain ⟨act,equiv⟩ := issued last fin e yes wf
  obtain ⟨ok,eq⟩ := closed fin act (new_valid yes.valid wf).1
    ((cut T L f v).shorter (by omega))
  exact ⟨ok,by rw [←eq];exact equiv⟩

end EqualEnd
end
end GSH.Fixture

