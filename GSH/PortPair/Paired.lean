module

public import GSH.PortPair.Sent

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


namespace PortRight
open PortFront
open PortLift Dossier PortProbe Bulletin PortPack
variable {v₀ v₁ v₂ : V}

variable {u₀ u₁ rest : Incidence.Program A M V D b Aux g.d}
    {k₀ k₁ : Nat} {ω : Incidence.Closing D M V} {π : LowPlan p M V}
    {name : VName p}

variable {cap : AuditCap A M (Record D M V b Aux) g.d}
    {Y : Type} {z₀ : V}
    {phi : AnswerKey p M V cap → Incidence.Program A M V D b Aux g.d →
      Incidence.Program A M V D b Aux g.d → Y}
    {read : ((J.press E cap phi).agenda.queries L).Reader}


open GSH.Fixture
variable {shift : Fin (3*g.d+1)} {state : read.Display}

variable {get : Y → Header p M V (Survey D V)}

open GSH.Fixture.Cove
variable {f f' : Geom.Frame A M (Record D M V b Aux) g.d}


variable (g₀ : Office J E read W B Z l get)
include g₀

theorem attached (relay : Relay f x f') (mid : History L x)
    (ok : f.Admissible L) (soft : f.kind.hard=false)
    (next : f'.Admissible L) (wf : WellFormed L v)
    (valid : Wake.Supported L read state)
    (entry : PortFront.First s f t) (sent : Emitted read get t state f.payload.left) :
    Settles J E W l f' v (read.pass T state (cutSeal (f.emit++(x++f'.emit++v))).1).2 := by
  obtain ⟨u,past,eq⟩ := valid
  have all := mid.1.append (WellFormed.emit next)
  have right : History L (u++f.emit++x) := historic (Frame_history past ok soft) mid
  have own : (Cove.name u f).Own (Cove.name (u++f.emit++x) f') L
      (u++f.emit++remaining f (x++f'.emit++v)) := by
    rw [remaining,ite_eq_right (Bool.not_eq_true _ |>.mpr soft),first_cut mid.2]
    simpa only [List.append_assoc] using relay.own ok next u (remaining f' v)
  obtain ⟨S,x₁,y₁,i,openAt⟩ := sent.opened g₀.test g₀.cover g₀.decode g₀.safe.laws
    entry relay.1 eq past ok (all.append wf) own
  refine ⟨_,right,Cove.name u f,(Cove.name u f).saved.left.claim,S,x₁,y₁,i,?_⟩
  have done := openAt.closing W relay.2.2.2.1
  rw [remaining,ite_eq_right (Bool.not_eq_true _ |>.mpr soft),first_cut mid.2] at done
  simpa only [List.append_assoc] using done

theorem renewed (relay : Relay f x f') (mid : History L x)
    (ok : f.Admissible L) (next : f'.Admissible L) (wf : WellFormed L v) :
    Settles J E W l f' v
      (read.pass T (read.C.act ((template f).script T L),T.zero)
        (cutSeal (x++f'.emit++v)).1).2 := by
  let base := (template f).script T L
  have right : History L (base++x) := historic ((template f).legal T L (proper ok)).1 mid
  have own : (Cove.restart T L f).Own (Cove.name (base++x) f') L
      (play T L f (x++f'.emit++v)) := by
    rw [play,first_cut mid.2]
    simpa only [List.nil_append,List.append_assoc] using!
      (relay.fresh T L).own ((template f).admissible T L (proper ok)) next [] (remaining f' v)
  obtain ⟨i,e⟩ := afresh J E l g₀.test g₀.cover g₀.safe.laws read ok
    ((mid.1.append (WellFormed.emit next)).append wf) own
  refine ⟨_,right,Cove.restart T L f,(Cove.restart T L f).saved.left.claim,
    FirstSite.empty A M V D b Aux g.d,[],play T L f (x++f'.emit++v),i,?_⟩
  have done := e.closing W relay.2.2.2.1
  unfold play at done ⊢
  rw [first_cut mid.2] at done ⊢
  simpa only [List.append_assoc] using done


end PortRight
end
end GSH.Mixed.Cold

