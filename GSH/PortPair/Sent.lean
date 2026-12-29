module

public import GSH.PortPair.Office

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

theorem single (ok : f.Admissible L) (wf : WellFormed L v)
    (left : f.kind.left) (right : f.kind.right)
    (valid : Wake.Supported L read state)
    (entry : PortFront.First s f t) (sent : Emitted read get t state f.payload.left) :
    Settles J E W l f v (read.pass T state (cutSeal (f.emit++v)).1).2 := by
  obtain ⟨u,past,eq⟩ := valid
  have on : f.kind≠.passive := by intro no;rw [no] at left;contradiction
  have own : (Cove.name u f).Own (Cove.name u f) L (u++f.emit++remaining f v) :=
    doubled (known on ok rfl) left right
  obtain ⟨S,x,y,i,openAt⟩ := sent.opened g₀.test g₀.cover g₀.decode g₀.safe.laws
    entry left eq past ok wf own
  exact ⟨u,past,_,_,S,x,y,i,openAt.closing W right⟩

theorem begins (ok : f.Admissible L) (left : f.kind.left) (none : f.kind.right=false)
    (hard : f.kind.hard) (valid : Wake.Supported L read state)
    (entry : PortFront.First s f t) (sent : Emitted read get t state f.payload.left) :
    (read.pass T state f.emit).2=T.zero := by
  rw [sent.discharged g₀.test g₀.cover g₀.decode g₀.safe.laws
    entry left valid ok hard g₀.marker g₀.safe.typed,none]
  rfl

omit g₀ in
theorem historic (first : History L u) (second : History L v) : History L (u++v) :=
  ⟨first.1.append second.1,by rw [seals_append,first.2,second.2]⟩

omit g₀ in
theorem first_cut (past : seals x=0)
    (f : Geom.Frame A M (Record D M V b Aux) g.d)
    (v : Incidence.Program A M V D b Aux g.d) :
    (cutSeal (x++f.emit++v)).1=x++f.emit++remaining f v := by
  rw [List.append_assoc,Tape.clear past]
  change x++(cutSeal (f.emit++v)).1=_
  rw [first_seal,List.append_assoc]

end PortRight
end
end GSH.Mixed.Cold

