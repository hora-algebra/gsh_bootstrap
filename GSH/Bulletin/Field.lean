module

public import GSH.Bulletin.Cap

@[expose] public section

/-! The question is answered before the possible new order at the mark.
It applies even when the step being queried makes an immediate payment. -/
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

variable {S S₁ : RegisterState A M V D b Aux g.d}
    {cap : AuditCap A M (Record D M V b Aux) g.d}
    {X Y : Type}
namespace Bulletin
variable {f : Journal A M (Record D M V b Aux) g.d → Nat → Nat → X}
    {phi : AnswerKey p M V cap → Incidence.Program A M V D b Aux g.d →
      Incidence.Program A M V D b Aux g.d → Y}
    {w' : Journal A M (Record D M V b Aux) g.d}

variable {get : Y → Header p M V X}
    {read : ((J.press E cap phi).agenda.queries L).Reader}

def answer (read : ((J.press E cap phi).agenda.queries L).Reader)
    (get : Y → Header p M V X) (c : read.C.Prefix)
    (y : Incidence.Program A M V D b Aux g.d) :=
  (read.pending c y).2.map fun e => get e.fields

theorem fields (G : Agenda T p (Record D M V b Aux) (Content p M V)
      (Publication p M V cap) Y g.d) (e : AnswerKey p M V cap)
    (x y : Incidence.Program A M V D b Aux g.d) :
    (G.round.step e x y).fields=G.query e x y := by
  rw [Agenda.round]
  dsimp only
  unfold Agenda.output
  split <;> rfl

theorem read_at (cover : Covered J E cap)
    (decode : Accurate cap f phi get)
    (reach : Dossier.Arrived J E S (x++y)) (before : S.Quiet J E (x++y) x.length)
    (positive : x≠[]) :
    answer read get (read.C.act (erase S.past++x)) y=
      some (S.start,S.cache,f (S.script (x++y)) S.first (S.first+headAt x)) := by
  have h := before.judged cover reach.one (reach.opens (phi:=phi) cover) positive
  rw [answer,read.pending_act]
  change ((((J.press E cap phi).agenda.round.answer (erase S.past++x) y)).map
    fun e => get e.fields)=_
  rw [h.1,Option.map_some]
  rw [fields]
  exact congrArg some (decode S x y)

theorem now (cover : Covered J E cap)
    (decode : Accurate cap f phi get)
    (wait : Dossier.Waiting J E u y S x) (positive : x≠[]) :
    answer read get (read.C.act u) y=
      some (S.start,S.cache,f (S.script (x++y)) S.first (headAt u)) := by
  rw [←wait.place,head_advance,erase_head]
  exact read_at cover decode wait.arrived (wait.quiet.down (Nat.le_succ _)) positive

end Bulletin

end
end GSH.Mixed.Cold

