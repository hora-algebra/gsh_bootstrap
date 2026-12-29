module

public import GSH.PortSignal.Pack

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


namespace PortSignal

open Beacon PortPack Mix.Residues
variable {x₀ x₁ : Int} {v₀ : D.W.Raw} {j₀ : D.W.Mark} {s₀ : Fin n}

open Dossier Bulletin
variable {cap : AuditCap A M (Record D M V b Aux) g.d}
    {Y : Type} {μ : Start p M V}
    {phi : AnswerKey p M V cap → Incidence.Program A M V D b Aux g.d →
      Incidence.Program A M V D b Aux g.d → Y}
    {read : ((J.press E cap phi).agenda.queries L).Reader}
    {get : Y → Header p M V (Pulse D M V)}

abbrev Pad (D : Ports U n) (M V : Type) :=
  Ink.ProbeType U M V × Pulse D M V

def mix (J : Dispatching F) (E : Ledger F) (l : Nat)
    (w : Journal A M (Record D M V b Aux) g.d)
    (r q : Nat) : Pad D M V :=
  (Ink.query J E w r q,signal E l w r q)

theorem pair (J : Dispatching F) (E : Ledger F) (l : Nat) (hv : Listed V) :
    Arc (mix J E l) := (Ink.arc J E hv).two (measured E l hv) Prod.mk

theorem finite (D : Ports U n) (hm : Listed M) (hv : Listed V) :
    Listed (Pad D M V) := (Ink.finite U hm hv).prod (listed D hm hv)

end PortSignal

namespace Bulletin.Advanced
variable {cap : AuditCap A M (Record D M V b Aux) g.d}
    {Y X X' : Type}
    {phi : AnswerKey p M V cap → Incidence.Program A M V D b Aux g.d →
      Incidence.Program A M V D b Aux g.d → Y}
    {bits : Y → Header p M V (X × X')}
    {f : Journal A M (Record D M V b Aux) g.d → Nat → Nat → X}
    {g₀ : Journal A M (Record D M V b Aux) g.d → Nat → Nat → X'}

theorem left (adv : Advanced cap (fun w r q => (f w r q,g₀ w r q)) phi bits) :
    Advanced cap f phi (fun e => ((bits e).1,(bits e).2.1,(bits e).2.2.1)) := by
  intro S x y a
  dsimp only
  rw [adv]

theorem right (adv : Advanced cap (fun w r q => (f w r q,g₀ w r q)) phi bits) :
    Advanced cap g₀ phi (fun e => ((bits e).1,(bits e).2.1,(bits e).2.2.2)) := by
  intro S x y a
  dsimp only
  rw [adv]

end Bulletin.Advanced
end
end GSH.Mixed.Cold

