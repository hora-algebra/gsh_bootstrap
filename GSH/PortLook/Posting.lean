module

public import GSH.PortLook.Delay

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

def Advanced (cap : AuditCap A M (Record D M V b Aux) g.d)
    (f : Journal A M (Record D M V b Aux) g.d → Nat → Nat → X)
    (phi : AnswerKey p M V cap → Incidence.Program A M V D b Aux g.d →
        Incidence.Program A M V D b Aux g.d → Y)
    (get : Y → Header p M V X) :=
  ∀ (S : RegisterState A M V D b Aux g.d) x y a,
    get (phi (S.written cap) (x++[a]) y) =
      (S.start,S.cache,f (S.script (x++(a::y))) S.first (S.first+headAt x))

def pair (phi : AnswerKey p M V cap → Incidence.Program A M V D b Aux g.d →
        Incidence.Program A M V D b Aux g.d → Y) (e : AnswerKey p M V cap)
    (x y : Incidence.Program A M V D b Aux g.d) :=
  (phi e x y,move (phi e) x y)

theorem pair_ok (tested : ∀ e, Bilateral (phi e)) (e : AnswerKey p M V cap) :
    Bilateral (pair phi e) := (tested e).two (backed (tested e)) Prod.mk

theorem regular (h : Accurate cap f phi get) :
    Accurate cap f (pair phi) (get ∘ Prod.fst) := fun _ _ _ => h ..

theorem advanced (h : Accurate cap f phi get) :
    Advanced cap f (pair phi) (get ∘ Prod.snd) := by
  intro S x y a
  change get (move (phi (S.written cap)) (x++[a]) y)=_
  rw [moved,h]

def ask (read : ((J.press E cap phi).agenda.queries L).Reader)
    (get : Y → Header p M V X) (c : read.C.Prefix)
    (y : Incidence.Program A M V D b Aux g.d) :=
  match y with
  | [] => none
  | a::u => answer read get (read.C.step c a) u

theorem looked (cover : Covered J E cap)
    (decode : Advanced cap f phi get)
    (wait : Dossier.Waiting J E u y S x) (right : y≠[]) :
    ask read get (read.C.act u) y=
      some (S.start,S.cache,f (S.script (x++y)) S.first (headAt u)) := by
  cases y with
  | nil => contradiction
  | cons a z =>
    have yes : Dossier.Arrived J E S ((x++[a])++z) := by
      rw [List.append_assoc,List.singleton_append]; exact wait.arrived
    have quiet : S.Quiet J E ((x++[a])++z) (x++[a]).length := by
      rw [List.append_assoc,List.singleton_append,List.length_append]; exact wait.quiet
    have h := (quiet.judged cover yes.one (yes.opens (phi:=phi) cover) (by simp)).1
    have step : read.C.step (read.C.act u) a=read.C.act (u++[a]) := read.C.run_act u [a]
    rw [ask,step,answer,read.pending_act,←wait.place,head_advance,erase_head,List.append_assoc]
    change (((J.press E cap phi).agenda.round.answer (erase S.past++(x++[a])) z).map
      fun e => get e.fields)=_
    rw [h,Option.map_some,fields]
    exact congrArg some (decode S x z a)

end Bulletin

end
end GSH.Mixed.Cold

