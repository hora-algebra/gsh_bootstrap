module

public import GSH.EqualEnd.Shape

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


theorem clean_tail (T : Action A M V) {w : Word A} (nonempty : 0<w.length)
    (z : Option M) : (scan T z (Tape.plain w : Tape A M Aux d)).2=none := by
  cases w with
  | nil => contradiction
  | cons a w => exact lastGap_plain T w

theorem no_gap (T : Action A M V) (positive : 0<L) (yes : ActiveFrame L t u f v) :
    lastGap T (u++f.emit)=none := by
  obtain ⟨long,eq⟩ := yes.valid.pure yes.active
  rw [eq,←List.append_assoc,←List.append_assoc,lastGap_append,lastGap_append]
  rw [clean_tail T (by omega)]
  rfl

theorem edge (T : Action A M V) (a : A) (positive : 0<L) (yes : ActiveFrame L t u f v) :
    base T a t (endAt u f)=base T a v 0 := by
  rw [yes.text,base,decorated_append,List.getElem?_append_right]
  · rw [no_gap T positive yes,decorated_length,
      show endAt u f-(letters (u++f.emit)).length=0 by simp [endAt,headAt]]
    rfl
  rw [decorated_length]
  simp [endAt,headAt]

namespace Matched
variable (m : Matched L t t' u r₀ v f f')
include m

theorem body (T : Action A M V) (a : A) (loc : i+endAt r₀ f'=j+endAt u f)
    (lo : headAt u<i) (lo' : headAt r₀<j) (before : i<endAt u f) :
    base T a t i=base T a t' j := by
  have before' : j<endAt r₀ f' := by omega
  rw [m.first.text,m.second.text,base_frame m.first.valid m.first.active lo before,
    base_frame m.second.valid m.second.active lo' before']
  exact congrArg (fun x => (x,none)) (m.literal a (by
    unfold endAt at *
    unfold headAt at *
    omega))

theorem bases (T : Action A M V) (a : A) (positive : 0<L)
    (loc : i+endAt r₀ f'=j+endAt u f) (lo : headAt u<i) (lo' : headAt r₀<j) :
    base T a t i=base T a t' j := by
  rcases Nat.lt_trichotomy i (endAt u f) with early | exactAt | late
  · exact m.body T a loc lo lo' early
  · rw [exactAt,show j=endAt r₀ f' by omega,edge T a positive m.first,edge T a positive m.second]
  have h := m.same_tail.base T a (i:=i-endAt u f) (by omega)
  rwa [show endAt u f+(i-endAt u f)=i by omega,
    show endAt r₀ f'+(i-endAt u f)=j by omega] at h

end Matched
end EqualEnd
end
end GSH.Fixture

