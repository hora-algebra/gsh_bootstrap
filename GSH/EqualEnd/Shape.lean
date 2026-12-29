module

public import GSH.FirstSite.Waiting
public import GSH.Mixed.Geom.LowParallel

@[expose] public section

/-! A replacement may alter the length of a retained power
and the numerical account, including its hard bit. For a U
the closing gap and the entire suffix keep their geometric
meaning relative to the right ends of the two powers. -/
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


theorem line_add (a : A) (u v : Word A) {i j : Nat}
    (same : i+(u++v).length=j+v.length) :
    High.line a v i=High.line a (u++v) j := by
  rw [List.length_append] at same
  simp only [High.line,Int.toNat_natCast,List.getElem?_append_right (show u.length≤j by omega),
    show j-u.length=i by omega]

theorem power_tail (a : A) (w : Word A) (m n : Nat) {i j : Nat}
    (same : i+(power w n).length=j+(power w m).length) :
    High.line a (power w m) i=High.line a (power w n) j := by
  rcases Nat.le_total m n with mn | nm
  · rw [show n=n-m+m by omega,power_add] at same ⊢
    exact line_add _ _ _ same
  · rw [show m=m-n+n by omega,power_add] at same ⊢
    exact (line_add _ _ _ same.symm).symm

structure Matched (L : Nat) (t t' u r₀ v : Incidence.Program A M V D b Aux g.d)
    (f f' : Frame A M (Record D M V b Aux) g.d) : Prop where
  first : ActiveFrame L t u f v
  second : ActiveFrame L t' r₀ f' v
  wf : WellFormed L v
  pattern : f.block=f'.block
  trim : f.endTrim=f'.endTrim
  force : (f.kind.right ∧ f.kind.hard=false) ↔ (f'.kind.right ∧ f'.kind.hard=false)

namespace Matched
variable (m : Matched L t t' u r₀ v f f')
include m

theorem symm : Matched L t' t r₀ u v f' f :=
  ⟨m.second,m.first,m.wf,m.pattern.symm,m.trim.symm,m.force.symm⟩

theorem literal (a : A) (same : i+f'.writing.length=j+f.writing.length) :
    High.line a f.writing i=High.line a f'.writing j := by
  rw [Frame.writing,Frame.writing,m.pattern] at same ⊢
  exact power_tail a _ _ _ same

theorem same_tail : Together t t' (endAt u f) (endAt r₀ f') 0 :=
  ⟨u++f.emit,r₀++f'.emit,v,m.first.text,m.second.text,width_advance _ _,width_advance _ _⟩

end Matched
end EqualEnd
end
end GSH.Fixture

