module

public import GSH.Mixed.Geom.WindowRank
public import GSH.EqualEnd.Panel

@[expose] public section

/-! A synthetic U keeps the counting table of the physical U.
First change the preceding history at a compressed, nonnegative
representative. Then restrict the resulting word to its first
episode using the endpoint itself as the exposing site. -/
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


theorem issued_table (last : Boundary.AtLast F) (fin : F.Final)
    (e : Receipt F S t (name u f) o) (long : 1≤p.L.H)
    (table : WindowOffer F t (F.uFirst S t (name u f).output) q o post)
    (eq : q+(restart T L f).output=q'+(name u f).output) :
    let z := restart T L f
    let y := full T L f v
    Receipt F S y z o ∧ WindowOffer F y (F.uFirst S y z.output) q' o post := by
  intro z y
  have m := softened T r.old r.no r.wf
  have w : West (name u f) z := new_match r.left r.no
  let i := (name u f).saved.atU (name u f).right
  let j := z.saved.atU z.right
  have a : (headAt u:Int)<i := e.margin
  have b : (z.input:Int)<j := margin T r.old.valid
  have c : i+z.output=j+(name u f).output := shift w
  have d : i.toNat+z.output=j.toNat+(name u f).output := by omega
  have x : i=(i.toNat:Int) := by omega
  have h : j=(j.toNat:Int) := by omega
  have right : WellFormed L y :=
    ((template f).legal T L (proper r.old.valid)).1.1.append r.wf
  have pair := m.suffix last fin (present r.old e.ready) e.ready.1 right d
    (by omega) (Nat.zero_le _) (e.past x)
  have seen : z.Known L y := known m.second.active m.second.valid m.second.text
  obtain ⟨ok,_⟩ := e.transfer w seen b x h pair
  change q+z.output=q'+(name u f).output at eq
  exact ⟨ok,table.shift pair long (e.aim x) (ok.aim h) (by omega)⟩

theorem offered (last : Boundary.AtLast F) (fin : F.Final)
    (e : Receipt F S t (name u f) o) (long : 121≤p.L.H)
    (table : WindowOffer F t (F.uFirst S t (name u f).output) q o post)
    (eq : q+(restart T L f).output=q'+(name u f).output)
    (past : q≤(name u f).output+headAt (cutSeal v).1) :
    let z := restart T L f
    let y := play T L f v
    Receipt F S y z o ∧ WindowOffer F y (F.uFirst S y z.output) q' o post := by
  intro z y
  obtain ⟨old,prices⟩ := r.issued_table last fin e (by omega) table eq
  have fit : SamePast (full T L f v) y q' := (cut T L f v).shorter (by omega)
  have early := prices.later old.ready.1 (by omega)
  obtain ⟨ready,same⟩ := closed fin old (new_valid r.old.valid r.wf).1
    (fit.shorter (Nat.le_of_lt early))
  refine ⟨ready,?_⟩
  rw [←same]
  exact prices.cut old.ready.1 ready.ready.1 fin long fit

end Birth
end EqualEnd
end
end GSH.Fixture

