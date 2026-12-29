module

public import GSH.EqualEnd.Addresses

@[expose] public section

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


theorem drops (present : v≠[]) (wf : WellFormed L v)
    (last : Closes L (u++v) x f) : ∃ r g, Closes L v r g := by
  have e := finish_here (w:=u++v) (u:=x) (v:=[]) (f:=f)
    (by rw [List.append_nil];exact last.ending)
  rcases e.split with ⟨_,_,bad⟩ | hit
  · exact (present (List.append_eq_nil_iff.mp bad.symm).2).elim
  obtain ⟨d⟩ := hit.display wf
  exact ⟨d.pre,d.frame,d.eq.trans (List.append_nil _),d.valid,by rw [←d.kind];exact last.hard⟩

theorem shifted (last : F.Final) (present : v≠[]) (wf : WellFormed L v)
    (yes : ActiveFrame L t u f v) :
    F.stop t=endAt u f+F.stop v := by
  rw [yes.text,last,last]
  by_cases seen : ∃ y f', Closes L v y f'
  · obtain ⟨y,f',h⟩ := seen
    rw [lastBound.last (h.prepend _),lastBound.last h,halt,halt,head_advance,width_advance]
    have := f'.startTrim.isLt
    have := F.space.facts
    have := F.space.large
    change _+_+_-_=(name u f).output+_
    omega
  have no : ¬∃ y f', Closes L (u++f.emit++v) y f' := by
    rintro ⟨y,f',h⟩
    exact seen (drops present wf h)
  rw [lastBound.whole _ no,lastBound.whole _ seen,head_advance,width_advance,Nat.add_assoc]
  rfl

theorem present (yes : ActiveFrame L t u f v)
    (m : F.uReady S t (endAt u f)) : v≠[] := by
  rintro rfl
  have bound := (F.u_bound S m).2
  have earlier := F.u_strict S m
  conv at bound => rhs; rw [yes.text,List.append_nil,width_advance]
  change _≤endAt u f at bound
  omega

end EqualEnd
end
end GSH.Fixture

