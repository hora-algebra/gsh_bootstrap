module

public import GSH.EqualEnd.Literal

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

namespace Matched
variable (m : Matched L t t' u r₀ v f f')
include m


theorem crossing (T : Action A M V) (a : A) (large : 3*g.d<L)
    (yes : bridge T a t (endAt u f)) : bridge T a t' (endAt r₀ f') := by
  obtain ⟨_,q,pos,small,clean⟩ := yes
  have size := (m.first.valid.pure m.first.active).1
  have size' := (m.second.valid.pure m.second.active).1
  let here := endAt u f
  let there := endAt r₀ f'
  have l : headAt u+L≤here := Nat.add_le_add_left size _
  have r : headAt r₀+L≤there := Nat.add_le_add_left size' _
  have same (j : Nat) (start : there-3*g.d≤j) :
      base T a t' j=base T a t (j+here-there) :=
    (m.bases T a (by omega) (by omega) (by omega) (by omega)).symm
  refine ⟨(finish_here m.second.text).active m.second.active,q,pos,small,?_,?_⟩
  · intro j lo hi
    rw [same _ lo]
    exact clean.unmarked _ (by omega) (by omega)
  · intro j lo hi
    rw [same _ (by omega),same _ lo,show j+q+here-there=j+here-there+q by omega,
      clean.period _ (by omega) (by omega)]

theorem signals (T : Action A M V) (R : Raw A g) (space : Wide s g.d L)
    (loc : i+endAt r₀ f'=j+endAt u f) (lo : headAt u<i) (lo' : headAt r₀<j) :
    signal T R.letter t i=signal T R.letter t' j := by
  let a := R.letter
  have large : 3*g.d<L := by have := space.facts;omega
  rcases Nat.lt_trichotomy i (endAt u f) with early | exactAt | late
  · rw [signal_ext (before_end m.first.text lo early),
      signal_ext (before_end m.second.text lo' (by omega))]
    exact m.body T a loc lo lo' early
  · have h : bridge T a t (endAt u f) ↔ bridge T a t' (endAt r₀ f') :=
      ⟨m.crossing T a large,m.symm.crossing T a large⟩
    rw [signal,signal,m.bases T a (by omega) loc lo lo',exactAt,show j=endAt r₀ f' by omega,h]
  have h := observed_append (T:=T) (R:=R) m.wf (u++f.emit) (r₀++f'.emit)
    space (i:=i-endAt u f) (by omega)
  rw [←m.first.text,←m.second.text,width_advance,width_advance] at h
  change observed T R t (endAt u f+(i-endAt u f))=observed T R t' (endAt r₀ f'+(i-endAt u f)) at h
  rwa [show endAt u f+(i-endAt u f)=i by omega,
    show endAt r₀ f'+(i-endAt u f)=j by omega] at h

end Matched
end EqualEnd
end
end GSH.Fixture

