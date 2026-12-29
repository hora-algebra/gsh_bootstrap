module

public import GSH.PortSignal.Supply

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

def protects (read : ((J.press E cap phi).agenda.queries L).Reader)
    (get : Y → Header p M V (Pulse D M V)) (state : read.C.Prefix)
    (d : Int) :=
  ∃ m : D.W.Mark, D.W.hitY d m ∧ Guard read get state d m.1

theorem granted (cover : Covered J E cap) (decode : Advanced cap (signal E l) phi get)
    (fin : F.Final) (hv : Listed V) (causal : Causal E)
    (wait : Waiting J E u y S x) (clear : seals u=0)
    (arrives : F.RegularArrival (S.script (x++y)) (headAt u))
    {job : Dispatch.Instructions D M V} {list : Dispatch.Lists p}
    {target : Int} {marker : Int → Prop}
    (win : job.shows list (headAt u) target s₀ marker x₀)
    (ranges : list.ranges=(listAt E l (u++y) (headAt u) S.start.past S.first).toRange)
    (old : list.old=(listAt E l (u++y) (headAt u) S.start.past S.first).prior) :
    protects read get (read.C.act u) (x₀-headAt u) := by
  refine ⟨_,win.2.2.1.exactY,grant cover decode fin hv causal wait clear arrives ?_ ?_⟩
  · rw [←ranges];exact win.1
  · rw [←old];exact win.2.2.2.2.1

theorem protects.actual (guard : protects read get (read.C.act u) ((cut:Int)-headAt u))
    (cover : Covered J E cap) (decode : Advanced cap (signal E l) phi get)
    (wait : Waiting J E u y S x) (right : y≠[]) :
    ∃ m : D.W.Mark, D.W.hitY ((cut:Int)-headAt u) m ∧
      Open E l (S.script (x++y)) S.first (headAt u) S.start.past m.1 cut := by
  obtain ⟨m,hit,pass⟩ := guard
  exact ⟨m,hit,pass.active cover decode wait right⟩


end PortSignal

end
end GSH.Mixed.Cold

