module

public import GSH.FirstSite.Start

@[expose] public section

set_option autoImplicit false
namespace GSH.Fixture
noncomputable section
open Classical Mixed Mixed.PacketSpec Mixed.Cold
namespace FirstSite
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


theorem no_site (F : Almanac T R s C L (Record D M V b Aux))
    (wf : WellFormed L t) (yes : ActiveFrame L t [] f v)
    {i : Nat} (small : i≤f.writing.length) : ¬Alive (F.line t) i := by
  rintro ⟨live,site⟩
  obtain ⟨z,key,lo,_,_⟩ := (F.actual t wf).key site live
  have g := F.space.large
  have h := F.space.room
  have low : GSH.Sites.Low s (F.actual t wf).observed 0 f.writing.length :=
    ⟨f.q.val,yes.valid.positive,by rw [F.space.align]; exact f.q.isLt,periodic T R.letter yes⟩
  exact key (low.inside (Nat.zero_le _) (by omega))

open Dossier

abbrev empty (A M V : Type) {p : Param} {U : Beacon.Tables p}
    {n : Nat} (D : Beacon.Ports U n) (b : Nat) (Aux : Type) (d : Nat) :=
  Dossier.initial A M V (Record D M V b Aux) d p

theorem through (F : Almanac T R s C L (Record D M V b Aux))
    (wf : WellFormed L (f.emit++v)) (ok : f.Admissible L) (act : f.kind≠.passive)
    {i : Nat} (small : i≤f.emit.length) :
    let start := empty A M V D b Aux g.d
    let t := f.emit++v
    ¬Alive (F.changed (start.script t)) (start.position t i) := by
  intro start t
  have m : Journal.point [] t i≤f.writing.length := by
    have h := Journal.point_order [] (f.emit++v) small
    rw [Journal.cut] at h
    change _≤0+headAt f.emit at h
    simpa [headAt] using h
  intro h
  have r : Alive (F.line (Journal.erase (Journal.plain t))) (Journal.point [] t i) := h
  rw [Journal.returns] at r
  exact no_site F wf ⟨rfl,act,ok⟩ m r

end FirstSite
end
end GSH.Fixture

