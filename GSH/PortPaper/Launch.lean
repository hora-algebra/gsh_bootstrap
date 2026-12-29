module

public import GSH.PortPaper.Join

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

open GSH.Bidding
variable {S S₁ : RegisterState A M V D b Aux g.d}
    {A₀ A₁ : Solicits p} {δ δ' : Int}
    {h : Replacement p} {m₀ : Mandate p M V}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {W : Lens} {y₀ q₀ r₀ : Int} {brief : Option Int}
    {cut : Nat} {t₀ : Int}


namespace PortFront
open PortLift Dossier PortProbe Bulletin PortPack
variable {v₀ v₁ v₂ : V}

variable {Θ η : Nat}
    {cap : AuditCap A M (Record D M V b Aux) g.d}
    {Y : Type}
    {phi : AnswerKey p M V cap → Incidence.Program A M V D b Aux g.d →
      Incidence.Program A M V D b Aux g.d → Y}
    {read : ((J.press E cap phi).agenda.queries L).Reader}
    {get : Y → Header p M V (PortSignal.Pulse D M V)}



theorem activeV (guard : PortSignal.protects read get (read.C.act u) ((cut:Int)-headAt u))
    (test : ((J.press E cap phi).agenda.queries L).Tests)
    (cover : Covered J E cap) (decode : Advanced cap (PortSignal.signal E l) phi get)
    (laws : Laws T) (wait : Waiting J E u y S x) (can : Canonical u) (clear : seals u=0)
    (alone : a.Alone L (u++y))
    (visit : BeforeV F (S.script (x++y)) (headAt u) a.output)
    (safe : ∀ m, ¬S.Hazard J E (x++y) Θ η (E.beat S.past (x++y) x.length) m)
    (ex : Almanac.ExposedV W a cut y₀ q₀ r₀ brief)
    (arr : F.RegularArrival (S.script (x++y)) (headAt u))
    (pay : F.vData J.S J.reg J.step (u++y) a.output=
      some (T.act v₂ (prod T (between (u++y) (headAt u) (a.haltAt s))))) :
    Closing J E W a a l (u++y) (read.pass T (read.C.act u,v₂) y).2
      v₂ S x y (S.portAt (x++y) a) := by
  have ne : y≠[] := by
    intro empt
    have bound := alone.1.1.long.2.1
    rw [empt,List.append_nil] at bound
    exact Nat.not_le_of_gt visit.late bound
  exact (earnedV wait can alone visit safe ex arr pay
    (guard.actual cover decode wait ne) laws (wait.value_at read test cover laws clear _)).closing


end PortFront
end
end GSH.Mixed.Cold

