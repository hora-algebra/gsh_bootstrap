module

public import GSH.PortIssue.Forecast

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {A M V Aux : Type} {g : RawScale} {R : Raw A g}
    {C : Code A M} {s : GSH.Sites.Scale} {L n b : Nat}
    {p : Param} {U : GSH.Beacon.Tables p} {D : GSH.Beacon.Ports U n}
    {T : Action A M V}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {J : Dispatching F} {E : Ledger F}
    {a c z : PortRef A M V D b Aux g.d}
    {t t' x y v u : Incidence.Program A M V D b Aux g.d}
    {w : Journal A M (Record D M V b Aux) g.d}
    {i j k l m r q : Nat}
    {d : Bid p M V} {o : Ticket p M V}

open Journal Hot
namespace Dossier
variable {S S₁ : RegisterState A M V D b Aux g.d}


namespace Approved

variable (h : Approved J E S t a c i j k o d)
  (typed : Archive.Typed E)
  (tm : OnTime E (S.script t) a c (S.position t j) d.plan)
  (later : LaterChecks E (S.script t) c (S.position t j) d.plan)
include h typed tm later

theorem rest : (S.sample J E t).Rest E.times U (i+1) := by
  refine ⟨h.qualified tm typed,fun l' on => ⟨?_,?_⟩⟩
  · intro no
    cases h.toPortIssue.kind.symm.trans no.1.1
  rintro ⟨after,bound,visible,test,bad⟩
  rw [h.toPortIssue.boundary] at after
  rw [h.request typed] at bound
  change l'≤j at bound
  cases l' with
  | zero => omega
  | succ l =>
    have m := Archive.heard on
    have e : c.output<S.position t l := by
      rw [←h.toPortIssue.finish.2.1]
      exact point_strict _ m (Nat.lt_of_succ_lt_succ after)
    apply bad
    refine ⟨h.lasting tm bound,?_⟩
    by_cases slot : (E.announce (S.script t) (S.position t l)).isSlot
    · exact h.low_sign later m e bound slot
    exact h.high_sign typed later m e bound slot on visible test

theorem prospective : S.Prospective J E t (i+1) j d :=
  fresh.mpr ⟨h.eligible typed,h.toPortIssue.present,h.rest typed tm later,h.waited tm⟩

theorem due (funds : S.admitted F t j d.plan) : S.Due J E t (i+1) j d :=
  (prospect.mpr ⟨h.prospective typed tm later,funds⟩).forced h.toPortIssue.pending

end Approved

end Dossier
end
end GSH.Mixed.Cold

