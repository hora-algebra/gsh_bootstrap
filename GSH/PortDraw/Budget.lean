module

public import GSH.PortDraw.Approach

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
    {hist : Replacement p} {m₀ : Mandate p M V}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {W : Lens} {y₀ q₀ r₀ : Int} {brief : Option Int}
    {cut : Nat} {t₀ : Int}


namespace PortFront
open PortLift Dossier PortProbe Bulletin PortPack
variable {v₀ v₁ v₂ : V} {rank : Rank p} {offer : Response p M V} {tag : Bool}
    {log base : Journal A M (Record D M V b Aux) g.d} {qd kd ka : Nat}
    {x₁ : Incidence.Program A M V D b Aux g.d} {post : Option Nat}

open GSH.Fixture GSH.Fixture.EqualEnd Mix.Microscopic
variable {d₀ d₁ : Int} {i' c₀ c₁ : Nat} {lam : D.E.Mark}

open GSH.Settling
variable {ahead : Dispatch.Out p M V}
    {x' : Incidence.Program A M V D b Aux g.d}
    {f f' : Geom.Frame A M (Record D M V b Aux) g.d}

open GSH.Joining
variable {Y Fields : Type} {Q : Inquiry (Symbol A M (Record D M V b Aux) g.d) Fields V}
    {rho : Q.Reader} {door : Interface rho Y}
    {v₃ v₄ : rho.Display}
    {w₁ w₂ : Wire A M (Record D M V b Aux) Y g.d}

variable {wd wa wc : Wire A M (Record D M V b Aux) Y g.d}
    {ls ts : Incidence.Program A M V D b Aux g.d}
    {n₀ slack h₀ offset : Nat} {code : Option Nat}

theorem funded (h : Labels.Assigned F Prod.fst ls ts wd wa wc c₀ cut k n₀)
    (fin : F.Final)
    (old : erase log=openedTape u w₁)
    (prior : Joining.Earlier L wd w₁ u c₀ c₁)
    (cost : (F.line (erase log)).clock s.δ c₁+wireLead p*s.δ≤(F.line (erase log)).clock s.δ qd) :
    Advance F w₁ wc u c₁ k := by
  rw [wireLead_eq] at cost
  unfold Dossier.lead at cost
  refine h.forward (q:=qd) fin prior ?_
  rw [←old]
  omega

theorem direct_cut (h : Labels.Assigned F Prod.fst ls ts wd wa wc c₀ cut k n₀)
    (fin : F.Final) (last : Boundary.AtLast F)
    (old : erase log=openedTape u w₁)
    (prior : Joining.Earlier L wd w₁ u c₀ c₁)
    (cost : (F.line (erase log)).clock s.δ c₁+wireLead p*s.δ≤(F.line (erase log)).clock s.δ qd)
    (live : qd<F.stop (erase log))
    (new : erase (S.script t)=openedTape v w₂)
    (anchor : Anchor F wa w₂ v cut h₀)
    (early : S.first≤headAt v)
    (far : (F.line (erase (S.script t))).clock s.δ (headAt v+(cut-h₀))+449*s.δ≤
      (F.line (erase (S.script t))).clock s.δ q)
    (pay : qd+cut+headAt v=q+c₁+h₀) :
    ∃ i, S.position t i=q ∧ Landed F log qd S t w₁ w₂ i (c₁+k) (headAt v+(cut+k-h₀)) := by
  have span : (F.line (openedTape v w₂)).clock s.δ (headAt v+(cut-h₀))+449*s.δ≤
      (F.line (openedTape v w₂)).clock s.δ q := by rwa [←new]
  have done : ∃ i, Landed F log qd S t w₁ w₂ i (c₁+k) (headAt v+(cut+k-h₀)) := by
    rw [show headAt v+(cut+k-h₀)=headAt v+(cut-h₀)+(cut+k-max cut h₀) by omega]
    exact on_wire old new (funded h fin old prior cost) (h.anchored fin anchor span) fin last
      (by omega) cost live
  obtain ⟨i,d⟩ := done
  exact ⟨i,d.adjusted (Nat.le_of_lt (anchor.after h.receiver (by decide))) pay,d⟩


end PortFront
end
end GSH.Mixed.Cold

