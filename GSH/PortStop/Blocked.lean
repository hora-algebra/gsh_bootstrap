module

public import GSH.PortStop.Final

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

variable {v₀ v₁ v₂ : V}
  {X : RegisterState A M V D b Aux g.d}
  {m₀ : Mandate p M V}
  {base : Journal A M (Record D M V b Aux) g.d}



namespace PortIssue
variable (e : PortIssue J E S t a c i)
  (hard : c.kind.hard)
include e hard

theorem declined (award : S.Granted J E t l j d) : l≠i+1 := by
  intro eq
  subst l
  obtain ⟨k,o,draw,_⟩ := award.applied
  have answer := (Dispatching.ordered_slot.mp draw).2.2.2.2
  change J.all (S.script t) (S.position t i) (S.position t k)=_ at answer
  rw [e.launch,J.low_visit e.opening.start.1,e.held hard] at answer
  contradiction

theorem no_later (award : S.Granted J E t l j d)
    (low : (S.poll J E t).role l=.slot) : (S.poll J E t).beginAt l<(S.poll J E t).beginAt (i+1) := by
  have plain : (S.poll J E t).role (i+1)=.slot := e.kind
  have early : l≠i+1 := e.declined hard award
  apply issue_lt.mpr
  apply Nat.lt_of_not_ge
  intro late
  have z := (S.poll J E t).pairwise (issue_lt.mpr (Nat.lt_of_le_of_ne late (Ne.symm early))) plain low
  have u : ((S.sample J E t).notice (i+1)).last<l := issue_lt.mp z
  rw [e.boundary,(e.closes hard).2.1] at u
  exact Nat.not_lt_of_ge (Nat.le_trans award.present award.positive.2) u

theorem blocked (enough : 22≤E.times.terminal) (typed : Archive.Typed E)
    (pre : Archive.allows E S.start.past (S.script t) S.first a.output
      (E.announce (S.script t) a.output)) :
    S.Quiet J E t (t.length+1) := by
  have prior : Archive.accepted J E S t i := by
    rw [Archive.prior typed e.valid e.mark,e.launch]
    exact pre
  intro l j d award _
  have o : i+1≤j := Nat.le_of_not_gt (e.quiet award)
  have after : (S.poll J E t).beginAt (i+1)<(S.poll J E t).hits l := by
    rw [award.hits]
    exact before_apply.mpr o
  exact Control.Episode.barred (E:=S.poll J E t) (i:=i+1) e.kind
    (Booklet.accepted prior.2 e.present) (e.cutoff hard enough)
      award.checks after (e.no_later hard award)

end PortIssue


end Dossier
end
end GSH.Mixed.Cold

