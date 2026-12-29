module

public import GSH.FirstSite.Vacant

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

open Dossier
variable {J : Dispatching F} {B : Ledger F}


theorem waiting (seg : Segment L (f.emit++v))
    (ok : f.Admissible L) (act : f.kind≠.passive) (no : f.kind.hard=false) :
    Waiting J B f.emit v (empty A M V D b Aux g.d) f.emit := by
  refine ⟨rfl,.start seg,?_⟩
  intro i j d granted small
  by_cases term : d.plan.mode=Pay.Mode.terminalV
  · obtain ⟨e,h⟩ := granted.end_eq term
    rw [List.length_append] at e
    have clear := h.count
    have a : v=[] := List.eq_nil_of_length_eq_zero (by omega)
    rw [a,List.append_nil,Frame.seals_emit,no] at clear
    contradiction
  exact through F seg.1 ok act (Nat.le_of_lt_succ small) (granted.ordinary term).2.2

theorem new_waiting (wf : WellFormed L v) (ok : f.Admissible L) :
    let initial := (template f).script T L
    Waiting J B initial (cutSeal v).1 (empty A M V D b Aux g.d) initial :=
  waiting (f:=renew T L f) (new_valid ok wf) ((template f).admissible T L (proper ok))
    (by intro h;cases h) rfl

end FirstSite
end
end GSH.Fixture

