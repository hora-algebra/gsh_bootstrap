module

public import GSH.PortPaper.High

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

namespace FreshV
variable (e : FreshV J E W a l t v₀ v₂ S x y i)
include e

theorem hard (laws : Laws T) (hard : a.kind.hard)
    (enough : 22≤E.times.terminal) (typed : Archive.Typed E)
    (wide : Almanac.Sufficient W F) : v₀=a.gain T := by
  obtain ⟨cut,_,_,_,_,_,m,ex,visit,_,_,ask⟩ := e.west
  rw [e.amount]
  exact e.toPortIssue.restored hard laws e.balance enough typed
    ((ask.pre visit).singleV typed e.toPortIssue.valid e.opening ex wide
      (PortSignal.awarded (D:=D) m.1 _))

theorem pair (rq : Request J E S (x++y) a a i r q m₀ v₁)
    (safe : Safety E l (B:=B) Z) (wide : Almanac.Lit W F B Z)
    (ready : ReadyV E l (S.script (x++y)) a) :
    ∃ j, Posting J E S x y i q j m₀ v₂ v₁ := by
  obtain ⟨cut,k,_,_,_,_,m,ex,visit,regular,hit,ask⟩ := e.west
  obtain ⟨_,_,give,granted⟩ := ready
  apply rq.settle safe.laws e.balance
  intro j _ _ _ yes
  refine yes.singleV safe.typed (ask.pre visit) (give.post yes.appointment.life _)
    safe.pilots wide (fun _ => ask.checks visit) (fun _ => give.checks) ex
    (PortSignal.awarded (D:=D) m.1 _) ?_ granted
  exact fun _ => ⟨k,m,visit.prev regular,hit,fun _ h => h⟩

end FreshV

end PortFront
end
end GSH.Mixed.Cold

