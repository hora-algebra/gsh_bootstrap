module

public import GSH.PortFront.Active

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

theorem Emitted.installed (gate : Emitted read get t state f.payload.left)
    (test : ((J.press E cap phi).agenda.queries L).Tests)
    (cover : Covered J E cap) (decode : Accurate cap (Permit E l) phi get)
    (laws : Laws T) (e : First s f t) (left : f.kind.left)
    (same : read.C.act u=state.1) (past : seals u=0)
    (whole : Segment L (u++f.emit++v)) (own : (Cove.name u f).Own c L (u++f.emit++v)) :
    ∃ S x y i, Opened J E (Cove.name u f) c l (u++f.emit++v)
      (read.pass T state (f.emit++v)).2 S x y i := by
  obtain ⟨r,R⟩ := e.literal
  have joined : u++f.emit++v=(u++t)++(r++v) := by rw [R];simp only [List.append_assoc]
  have clear : seals (u++t)=0 := by rw [seals_append,past,e.clean]
  rw [joined] at whole own
  obtain ⟨S,x,wait⟩ := waiting (J:=J) (E:=E) whole clear
  have stop := e.stop u
  have issue := wait.issued own (Nat.le_of_eq stop.symm)
    (Nat.le_trans (Nat.le_of_eq stop) (own.start.1.halt F.space).2)
  have west := gate.transfer same
  refine ⟨_,_,_,_,issue,wait.script.trans joined.symm,
    issue.debit left (wait.aligned (e.aligned u)) (wait.head.trans stop),?_,left,
    west.checked cover decode wait own.start.1 stop⟩
  have eq : read.pass T state t=(read.C.act (u++t),f.payload.left.claim) :=
    Prod.ext (by rw [read.control,←same,read.C.run_act]) gate.claim.symm
  rw [R,List.append_assoc,read.pass_append,eq]
  exact wait.value_at read test cover laws clear _

theorem Opened.hard (r : Opened J E a c l t v₀ S x y i)
    (laws : Laws T) (hard : c.kind.hard)
    (enough : 22≤E.times.terminal) (typed : Archive.Typed E) :
    v₀=c.gain T := by
  obtain ⟨_,e,_,w⟩ := r.west
  rw [r.amount]
  exact r.toPortIssue.restored hard laws r.balance enough typed
    (e.opening typed r.toPortIssue.valid r.opening r.left w)

end PortFront
end
end GSH.Mixed.Cold

