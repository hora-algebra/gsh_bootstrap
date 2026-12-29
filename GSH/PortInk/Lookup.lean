module

public import GSH.PortInk.Reading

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

open GSH.Beacon
open Mix.Residues
variable {u₀ : Start p M V} {σ : Echo U} {h : Replacement p}
    {d₀ : EarlierOrder p M V} {i₀ k₀ : Nat}

namespace Ink
open Bulletin

variable {cap : AuditCap A M (Record D M V b Aux) g.d}
    {Y : Type}
    {phi : AnswerKey p M V cap → Incidence.Program A M V D b Aux g.d →
      Incidence.Program A M V D b Aux g.d → Y}
    {read : ((J.press E cap phi).agenda.queries L).Reader}
    {get : Y → Header p M V (ProbeType U M V)}
    {S : RegisterState A M V D b Aux g.d}

def fetch (read : ((J.press E cap phi).agenda.queries L).Reader)
    (get : Y → Header p M V (ProbeType U M V)) (s : read.Display)
    (y : Incidence.Program A M V D b Aux g.d) :=
  (askAt read get s.1 y).map fun e => e.2.2 e.2.1 s.2

theorem admitted (read : ((J.press E cap phi).agenda.queries L).Reader)
    (cover : Covered J E cap)
    (decode : Advanced cap (query J E) phi get)
    (wait : Dossier.Waiting J E u y S x) (right : y≠[]) (v : V) :
    fetch read get (read.C.act u,v) y=
      some (physical J E (S.script (x++y)) S.first (headAt u) S.start S.cache v) := by
  change ((askAt read get (read.C.act u) y).map fun e => e.2.2 e.2.1 v)=_
  rw [lookedAt cover decode wait right,unguarded wait.arrived.valid]
  rfl


end Ink

end
end GSH.Mixed.Cold

