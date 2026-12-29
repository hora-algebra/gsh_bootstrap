module

public import GSH.PortLift.Guard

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


namespace PortLift
open Dossier PortProbe Bulletin PortPack
variable {cap : AuditCap A M (Record D M V b Aux) g.d}
    {Y : Type} {ω : Incidence.Opening D V}
    {phi : AnswerKey p M V cap → Incidence.Program A M V D b Aux g.d →
      Incidence.Program A M V D b Aux g.d → Y}
    {get : Y → Header p M V (Survey D V)}
    {read : ((J.press E cap phi).agenda.queries L).Reader}


theorem offer (cover : Covered J E cap)
    (decode : Accurate cap (Permit E l) phi get)
    (causal : Causal E) (cost : Sized E l) (hv : Listed V)
    (read : ((J.press E cap phi).agenda.queries L).Reader)
    (u : Incidence.Program A M V D b Aux g.d) (z : V) :
    ∃ ω, ω.claim=z ∧ ProtectedBy read get (read.C.act u) ω := by
  by_cases empty : ∃ y, Awake read (read.C.act u) y
  · obtain ⟨v,a⟩ := empty
    obtain ⟨valid,clear⟩ := a.valid
    obtain ⟨S,x,w⟩ := waiting (J:=J) (E:=E) valid clear
    have small := cost.enough valid.1 (headAt u) S.start.past S.first 0
    obtain ⟨ω,claim,h⟩ := Solicits.input _ D small (headAt u-100*(s.δ:Int)) z
    refine ⟨ω,claim,?_⟩
    intro y ay v eq
    have e := w.revise cost.fin hv ay.valid.1 clear
    rw [Bulletin.now cover decode e (ay.left cover e)] at eq
    subst_vars
    obtain rfl := Option.some.inj eq
    have same : SamePast (erase (S.script (x++y))) (u++v) (headAt u) :=
      ⟨u,y,v,e.script,rfl,Nat.le_refl _⟩
    exact prompt cost.fin causal e.arrived.valid valid.1 (Cold.Pending.clear _ _)
      (same.smooth _) h
  obtain ⟨ω,claim,_⟩ := Solicits.input _ D
    (cost.enough (t:=[]) WellFormed.nil 0 (vacant p) 0 0) 0 z
  exact ⟨ω,claim,fun y h => (empty ⟨_,h⟩).elim⟩

theorem ProtectedBy.permit (guard : ProtectedBy read get (read.C.act u) ω)
    (cover : Covered J E cap)
    (decode : Accurate cap (Permit E l) phi get)
    (wait : Waiting J E u y S x) (left : x≠[]) (right : y≠[]) :
    Permit E l (S.script (x++y)) S.first (headAt u) S.start.past ω :=
  guard y (up read cover wait left right) _ (Bulletin.now cover decode wait left)

end PortLift
end
end GSH.Mixed.Cold

