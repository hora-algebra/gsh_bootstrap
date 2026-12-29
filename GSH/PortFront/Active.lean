module

public import GSH.PortFront.Run
public import GSH.Wake.Gates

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
variable {cap : AuditCap A M (Record D M V b Aux) g.d}
    {Y : Type} {ω : Incidence.Opening D V}
    {phi : AnswerKey p M V cap → Incidence.Program A M V D b Aux g.d →
      Incidence.Program A M V D b Aux g.d → Y}
    {get : Y → Header p M V (Survey D V)}
    {read : ((J.press E cap phi).agenda.queries L).Reader}

variable {G : Geom.Run A} {active : Geom.Control R} {z : Word A}
    {v₀ v₁ : V} {prior : Geom.Prior}
    {f : Geom.Frame A M (Record D M V b Aux) g.d}
    {state : read.Display}
open GSH.Fixture

structure Emitted (read : ((J.press E cap phi).agenda.queries L).Reader)
    (get : Y → Header p M V (Survey D V))
    (e : Incidence.Program A M V D b Aux g.d) (state : read.Display)
    (ω : Incidence.Opening D V) : Prop where
  claim : ω.claim=(read.pass T state e).2
  earlier : ProtectedBy read get (read.pass T state e).1 ω

theorem activate (cover : Covered J E cap)
    (decode : Accurate cap (Permit E l) phi get)
    (causal : Causal E) (cost : Sized E l) (hv : Listed V)
    (read : ((J.press E cap phi).agenda.queries L).Reader)
    (e : Incidence.Program A M V D b Aux g.d)
    {state : read.Display} (honest : Wake.Supported L read state) :
    ∃ ω, Emitted read get e state ω := by
  obtain ⟨u,_,eq⟩ := honest
  obtain ⟨ω,claim,g⟩ := offer cover decode causal cost hv read (u++e) (read.pass T state e).2
  exact ⟨ω,claim,by rw [read.control,←eq,read.C.run_act];exact g⟩

theorem Emitted.transfer (gate : Emitted read get t state ω)
    (same : read.C.act u=state.1) :
    ProtectedBy read get (read.C.act (u++t)) ω := by
  rw [←read.C.run_act,same,←read.control]
  exact gate.earlier

theorem First.stop (e : First s f t)
    (u : Incidence.Program A M V D b Aux g.d) :
    headAt (u++t)=(Cove.name u f).haltAt s := by
  rw [head_advance]
  change _=headAt u+100*s.δ-f.startTrim.val
  have := e.length
  omega

structure Opened (J : Dispatching F) (E : Ledger F)
    (a c : PortRef A M V D b Aux g.d) (l : Nat)
    (u : Incidence.Program A M V D b Aux g.d) (v₀ : V)
    (S : RegisterState A M V D b Aux g.d)
    (x y : Incidence.Program A M V D b Aux g.d) (i : Nat) : Prop
    extends PortIssue J E S (x++y) a c i where
  text : erase (S.script (x++y))=u
  balance : LocalBasis J S (x++y) a x.length i a.saved.left.claim
  amount : v₀=S.resume J E x y a.saved.left.claim
  left : a.kind.left
  west : ∃ A₀ : Solicits p, Earlier A₀ E (S.script (x++y)) S.start.past S.first a.output 0 ∧
    A₀.Before F 0 l E.radius (S.script (x++y)) a ∧ A₀.Wants (a.left-0) a.saved.left


end PortFront
end
end GSH.Mixed.Cold

