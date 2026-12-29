module

public import GSH.PortInventory.Past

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

open GSH.Relocation Dossier Bulletin
variable {cap : AuditCap A M (Record D M V b Aux) g.d}
    {Y : Type} {μ : Start p M V}
    {phi : AnswerKey p M V cap → Incidence.Program A M V D b Aux g.d →
      Incidence.Program A M V D b Aux g.d → Y}
    {read : ((J.press E cap phi).agenda.queries L).Reader}
    {get : Y → Header p M V (Pulse D M V)}

theorem grantedAt (cover : Covered J E cap) (decode : Advanced cap (signal E l) phi get)
    (fin : F.Final) (hv : Listed V) (causal : Causal E)
    (wait : Waiting J E u y S x) (clear : seals u=0)
    (arrives : F.RegularArrival (S.script (x++y)) (headAt u))
    {job : Dispatch.Instructions D M V} {target : Int} {marker : Int → Prop}
    {size : Sized E (l+3)} {old : WellFormed L t} {new : WellFormed L t'}
    {miss : Nat → Prop}
    (win : job.shows (Bidding.queried (inventory size old new i j h r δ) F t miss i k m)
      i target s₀ marker x₀)
    (body : t'=u++y) (initial : j=headAt u)
    (prior : h=S.start.past) (first : r=S.first) (place : δ=(j:Int)-i) :
    protects read get (read.C.act u) (x₀-i) := by
  have master : (Relocation.rows E l t' j h r δ).left U x₀ := win.1
  have earlier : ∀ z, (Relocation.rows E l t' j h r δ).prior z →
      (job.requests s₀).prior.1.sees (x₀-z) := win.2.2.2.2.1
  have west := westShift master
  have oldAt := oldShift earlier
  rw [initial,prior,first,body] at west oldAt
  refine ⟨_,win.2.2.1.exactY,?_⟩
  rw [show x₀-i=x₀+δ-headAt u by omega]
  exact grant cover decode fin hv causal wait clear arrives west oldAt

end PortSignal
end
end GSH.Mixed.Cold

