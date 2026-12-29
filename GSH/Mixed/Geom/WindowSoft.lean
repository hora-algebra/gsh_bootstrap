module

public import GSH.Mixed.Geom.WindowBirth

@[expose] public section

/-! Put the actual U frame after an arbitrary new history.
The representative still sits strictly after the input, and
the transfer is by the displacement of the physical output. -/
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
    {u v x t y t' : Incidence.Program A M V D b Aux g.d}
    {a z c : PortRef A M V D b Aux g.d}
    {f : Frame A M (Record D M V b Aux) g.d}

variable {r₀ : Incidence.Program A M V D b Aux g.d}
    {f' : Frame A M (Record D M V b Aux) g.d}
    {i j h h' : Nat}

variable {o : Dispatch.Out p M V}


open GSH.Settling
variable {q q' : Nat} {post : Option Nat}
namespace Birth
variable (r : Birth F t u v f)
include r




theorem reissue (last : Boundary.AtLast F) (fin : F.Final)
    (e : Receipt F S t (name u f) o) (history : WellFormed L r₀)
    (long : 1≤p.L.H)
    (table : WindowOffer F t (F.uFirst S t (name u f).output) q o post)
    (eq : q+(name r₀ f).output=q'+(name u f).output) :
    let z := name r₀ f
    let y := r₀++f.emit++v
    Receipt F S y z o ∧ WindowOffer F y (F.uFirst S y z.output) q' o post := by
  intro z y
  have m : Matched L t y u r₀ v f f :=
    ⟨r.old,⟨rfl,r.old.active,r.old.valid⟩,r.wf,rfl,rfl,Iff.rfl⟩
  have w : West (name u f) z := ⟨rfl,rfl,rfl,rfl⟩
  let i := (name u f).saved.atU (name u f).right
  let j := z.saved.atU z.right
  have a : (headAt u:Int)<i := e.margin
  have c : i+z.output=j+(name u f).output := shift w
  have width : (name u f).output+headAt r₀=z.output+headAt u := by
    change endAt u f+headAt r₀=endAt r₀ f+headAt u
    unfold endAt
    omega
  have b : (headAt r₀:Int)<j := by omega
  have d : i.toNat+z.output=j.toNat+(name u f).output := by omega
  have x : i=(i.toNat:Int) := by omega
  have h : j=(j.toNat:Int) := by omega
  have right : WellFormed L y := (history.append (.emit r.old.valid)).append r.wf
  have pair := m.suffix last fin (present r.old e.ready) e.ready.1 right d
    (by omega) (by omega) (e.past x)
  have seen : z.Known L y := known m.second.active m.second.valid m.second.text
  obtain ⟨ok,_⟩ := e.transfer w seen b x h pair
  change q+z.output=q'+(name u f).output at eq
  exact ⟨ok,table.shift pair long (e.aim x) (ok.aim h) (by omega)⟩

end Birth
end EqualEnd
end
end GSH.Fixture
