module

public import GSH.PortSignal.Survey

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

theorem queried (d : Int) :
    signal E l w r k μ (key D d) v₀ ↔
      Open E l w r k μ.past v₀ ((k:Int)+d) := by
  have same : ((k:Int)-(-((key D d).val):Int))%D.plain=(k+d)%D.plain := by
    rw [Int.sub_neg,readKey]
    exact congr_add rfl (Int.emod_emod _ D.plain)
  exact ⟨fun e => Open.shifted e same,fun e => e.shifted same.symm⟩

def Guard (read : ((J.press E cap phi).agenda.queries L).Reader)
    (get : Y → Header p M V (Pulse D M V)) (state : read.C.Prefix)
    (d : Int) (v₀ : D.W.Raw) :=
  ∀ y, y≠[] → (read.pending state y).1 →
    ∀ v, askAt read get state y=some v → v.2.2 (key D d) v₀

theorem Guard.reads (guard : Guard read get (read.C.act u) δ v₀)
    (cover : Covered J E cap) (decode : Advanced cap (signal E l) phi get)
    (wait : Waiting J E u y S x) (right : y≠[]) :
    Open E l (S.script (x++y)) S.first (headAt u) S.start.past v₀ ((headAt u:Int)+δ) := by
  have cond : (read.pending (read.C.act u) y).1 := by
    rw [read.pending_act]
    exact wait.segment
  exact (queried _).mp (guard y right cond _ (lookedAt cover decode wait right))

theorem Guard.active (guard : Guard read get (read.C.act u) (cut-headAt u:Int) v₀)
    (cover : Covered J E cap) (decode : Advanced cap (signal E l) phi get)
    (wait : Waiting J E u y S x) (right : y≠[]) :
    Open E l (S.script (x++y)) S.first (headAt u) S.start.past v₀ cut := by
  have e := guard.reads cover decode wait right
  rwa [show (headAt u:Int)+(cut-headAt u)=cut by omega] at e

end PortSignal

end
end GSH.Mixed.Cold

