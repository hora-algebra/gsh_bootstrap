module

public import GSH.PortInk.Cache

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

abbrev ProbeType (U : Tables p) (M V : Type) :=
  Start p M V → Stored p M V → V → Ink U M V

theorem finite (U : Tables p) (hm : Listed M) (hv : Listed V) :
    Listed (ProbeType U M V) := by
  have listedS := Register.listed p.L (Content.listed p hm hv)
  exact Cold.arrows (Start.listed _ hm hv)
    (Cold.arrows listedS (Cold.arrows hv (Ink.listed U hm hv)))

def query (J : Dispatching F) (E : Ledger F)
    (w : Journal A M (Record D M V b Aux) g.d) (r q : Nat) :
    ProbeType U M V :=
  fun u c v =>
    ⟨v,fun k x => Almanac.permitted L w ∧ Archive.projection E w u.past r q k x,
      currentCache F w r q c,fun k i => Almanac.permitted L w ∧ EchoTable.before F w q k i,
      fun σ d => Almanac.permitted L w ∧ Queue.table J E w r q u σ d⟩

theorem arc (J : Dispatching F) (E : Ledger F) (hv : Listed V) :
    Arc (query J E) :=
  ((Archive.record E).two (EchoTable.record F) Prod.mk).two
    ((Queue.record J E hv).two (remember F) Prod.mk)
    (fun t rows u c v => Ink.mk v (t.1 u) (rows.2 c) t.2 (rows.1 u))

def physical (J : Dispatching F) (E : Ledger F)
    (w : Journal A M (Record D M V b Aux) g.d) (r q : Nat) :
    ProbeType U M V :=
  fun u c v => ⟨v,Archive.projection E w u.past r q,currentCache F w r q c,
    EchoTable.before F w q,
    Queue.table J E w r q u⟩

theorem unguarded (ok : Almanac.permitted L w) :
    query J E w r q=physical J E w r q := by
  funext u c v
  simp only [query,physical,ok,true_and]


end Ink

end
end GSH.Mixed.Cold

