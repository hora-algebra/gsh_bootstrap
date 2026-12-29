module

public import GSH.EqualEnd.Signals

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


theorem port (wf : WellFormed L t) (large : 10*g.d<L)
    (matchAt : i+endAt r₀ f'=j+endAt u f) (early : headAt u+10*g.d<i)
    (p₀ : Port t i) :
    ∃ p₁ : Port t' j, p₀.place+j=p₁.place+i ∧ (p₀.forced ↔ p₁.forced) := by
  have low := p₀.lower
  have high := p₀.upper
  rcases Nat.lt_trichotomy p₀.x (endAt u f) with before | now | later
  · exact (before_end m.first.text (by omega) before (p₀.read.active p₀.active)).elim
  · let l : Port t i :=
      ⟨endAt u f,_,_,_,_,finish_here m.first.text,m.first.active,by omega,by omega⟩
    let r : Port t' j :=
      ⟨endAt r₀ f',_,_,_,_,finish_here m.second.text,m.second.active,by omega,by omega⟩
    rw [p₀.unique l wf large]
    refine ⟨r,?_,m.force⟩
    change endAt u f+min f.endTrim.val (delay v)+j=
      endAt r₀ f'+min f'.endTrim.val (delay v)+i
    rw [m.trim];omega
  let z := p₀.x-endAt u f
  have q : 0<z := by unfold z;omega
  have here : p₀.x=endAt u f+z := by unfold z;omega
  have out := p₀.read
  rw [here] at out
  let r : Port t' j :=
    ⟨endAt r₀ f'+z,_,_,_,_,m.same_tail.output q out,p₀.active,by omega,by omega⟩
  refine ⟨r,?_,Iff.rfl⟩
  change p₀.x+min p₀.j.val (delay p₀.rest)+j=
      endAt r₀ f'+z+min p₀.j.val (delay p₀.rest)+i
  omega

end Matched
end EqualEnd
end
end GSH.Fixture

