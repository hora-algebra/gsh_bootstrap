module

public import GSH.PortFront.Restart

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
open GSH.Fixture GSH.Fixture.Cove

def remaining (f : Geom.Frame A M (Record D M V b Aux) g.d)
    (v : Incidence.Program A M V D b Aux g.d) :=
  if f.kind.hard then [] else (cutSeal v).1

theorem first_seal (f : Geom.Frame A M (Record D M V b Aux) g.d)
    (v : Incidence.Program A M V D b Aux g.d) :
    (cutSeal (f.emit++v)).1=f.emit++remaining f v := by
  rw [remaining]
  split
  · next h => rw [(f.through h).split,List.append_nil]
  · next h => rw [Tape.clear (by rw [Frame.seals_emit,ite_eq_right h])]

theorem segment (past : History L u) (ok : f.Admissible L) (wf : WellFormed L v) :
    Segment L (u++f.emit++remaining f v) := by
  rw [List.append_assoc,←first_seal]
  exact past.extend (front_segment (.frame ok wf))

theorem owner (ok : f.Admissible L) (left : f.kind.left)
    (u v : Incidence.Program A M V D b Aux g.d) :
    ∃ c, (name u f).Own c L (u++f.emit++v) := by
  have h : f.kind≠.passive := by intro g;rw [g] at left;contradiction
  apply PortRef.Open.holds
  refine ⟨known h ok rfl,?_⟩
  rintro ⟨_,e⟩
  have a : f.kind.left=false := e.roles.2.2.1
  rw [a] at left
  contradiction

theorem Emitted.opened (gate : Emitted read get t state f.payload.left)
    (test : ((J.press E cap phi).agenda.queries L).Tests)
    (cover : Covered J E cap) (decode : Accurate cap (Permit E l) phi get)
    (laws : Laws T) (e : First s f t) (left : f.kind.left)
    (same : read.C.act u=state.1) (past : History L u)
    (ok : f.Admissible L) (wf : WellFormed L v)
    (own : (name u f).Own c L (u++f.emit++remaining f v)) :
    ∃ S x y i, Opened J E (name u f) c l (u++f.emit++remaining f v)
      (read.pass T state (cutSeal (f.emit++v)).1).2 S x y i := by
  rw [first_seal]
  exact gate.installed test cover decode laws e left same past.2 (segment past ok wf) own

theorem Emitted.discharged (gate : Emitted read get t state f.payload.left)
    (test : ((J.press E cap phi).agenda.queries L).Tests)
    (cover : Covered J E cap) (decode : Accurate cap (Permit E l) phi get)
    (laws : Laws T) (e : First s f t) (left : f.kind.left)
    (honest : Wake.Supported L read state)
    (ok : f.Admissible L) (hard : f.kind.hard)
    (enough : 22≤E.times.terminal) (typed : Archive.Typed E) :
    (read.pass T state f.emit).2=if f.kind.right then f.payload.right.now else T.zero := by
  obtain ⟨u,past,same⟩ := honest
  obtain ⟨c,own⟩ := owner ok left u []
  have e₀ : remaining f []=[] := ite_eq_left hard
  have eq : c=name u f := by
    rcases own with ⟨_,rfl⟩ | mate
    · rfl
    have m := mate.positions
    have h := mate.2.1.long
    rw [List.append_nil,width_advance] at h
    have := F.length_pos
    omega
  subst c
  have seg := segment past ok (WellFormed.nil (D:=Record D M V b Aux) (α:=A) (M:=M) (d:=g.d))
  rw [e₀] at seg
  obtain ⟨_,_,_,_,r⟩ := gate.installed test cover decode laws e left same past.2 seg own
  have h := r.hard laws hard enough typed
  rw [List.append_nil] at h
  exact h

end PortFront
end
end GSH.Mixed.Cold

