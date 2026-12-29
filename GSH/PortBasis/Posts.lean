module

public import GSH.PortBasis.Basis
public import GSH.Mixed.Resumed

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
namespace Dossier
variable {S S₁ : RegisterState A M V D b Aux g.d}

variable {v₀ v₁ v₂ : V}
  {X : RegisterState A M V D b Aux g.d}
  {m₀ : Mandate p M V}
  {base : Journal A M (Record D M V b Aux) g.d}


def newValue (J : Dispatching F) (t : Incidence.Program A M V D b Aux g.d)
    (l j : Nat) (m₀ : Mandate p M V) (v₀ v₁ : V) : Bid p M V :=
  ⟨m₀,J.K.B.correct (T.act v₀ (Ordered T t l j)) v₁⟩

structure Request (J : Dispatching F) (E : Ledger F)
    (S : RegisterState A M V D b Aux g.d) (t : Incidence.Program A M V D b Aux g.d)
    (a c : PortRef A M V D b Aux g.d) (i r q : Nat) (m₀ : Mandate p M V) (v₁ : V) : Prop
    extends PortIssue J E S t a c i where
  slot : J.low (S.script t) a.output r=some (expected J (S.script t) a r m₀ v₁)
  position_ok : a.output≤r
  early : r≤headAt (S.script t)
  suitable : m₀.valid
  departure : Departure F (S.script t) t m₀ r q
  appointment : Appointment E (S.script t) a c q m₀

theorem Request.actual (e : Request J E S t a c i r q m₀ v₁) (laws : Laws T)
    (bt : LocalBasis J S t a l i v₀) :
    ∃ j k, S.position t j=q ∧ S.position t k=r ∧ Scheduled J E S t a c i j k
      (expected J (S.script t) a r m₀ v₁) (newValue J t l j m₀ v₀ v₁) := by
  let o := expected J (S.script t) a r m₀ v₁
  obtain ⟨j,k,y,x,go⟩ := e.toPortIssue.enact (o:=o) e.suitable e.position_ok e.early e.departure
  have stage : a.output≤S.position t k := x ▸ e.position_ok
  refine ⟨j,k,y,x,e.toPortIssue,by rw [x];exact e.slot,stage,go,?_,?_⟩
  · rw [Almanac.payoff,newValue,expected,←x]
    exact congrArg (Bid.mk m₀) (e.toPortIssue.offset laws bt stage go.2.2.1 go.within.1 v₁)
  rw [y];exact e.appointment

theorem Due.entered (e : S.Due J E (x++y) i j (newValue J (x++y) x.length j m₀ v₀ v₁))
    (laws : Laws T) (lo : x.length≤j) :
    S.resume J E x y v₀=
      if m₀.mode=Pay.Mode.terminalV then v₁
      else (S.advance F (x++y) j m₀).value J E ((x++y).drop j) v₁ := by
  rw [e.resumed laws lo]
  simp only [newValue,levy,on_tail,J.K.B.cancels]

theorem PortIssue.requestV (e : PortIssue J E S t a c i)
    (right : c.Writes) (yes : c.saved.right.packet.plan.fresh J.minV)
    (go : Departure F (S.script t) t (taskV c) (vstart F (S.script t) c) q)
    (appt : Appointment E (S.script t) a c q (taskV c)) :
    Request J E S t a c i (vstart F (S.script t) c) q (taskV c) c.saved.right.packet.y :=
  ⟨e,e.asksV right yes,Nat.le_trans e.opening.order (le_portPost _ _),e.post_room,
    trivial,go,appt⟩

variable {offer : Response p M V} {tag : Bool} {rank : Rank p}

theorem PortIssue.requestU (e : PortIssue J E S t a a i)
    (ready : F.uTimely J.S (S.script t) a.output r)
    (named : (offer.options rank).applies (F.line (erase (S.script t))) s.δ r q)
    (open₀ : a.kind.hard=false) (west : a.kind.right=false)
    (request : F.uData J.S (erase (S.script t)) a.output=some (offer,tag))
    (address : F.uRank J.S (erase (S.script t)) a.output r=some rank)
    (enough : E.times.near+E.times.delay≤(p.L.H+1)/2) :
    Request J E S t a a i r q (taskU offer rank) offer.y := by
  have early : r≤headAt (S.script t) := by
    rw [←erase_head]
    exact F.inside e.valid ready.1.2.2.1.1
  obtain ⟨go,appt⟩ := e.goU ready named enough
  exact ⟨e,e.high_request ready open₀ west request address named.1,
    Nat.le_trans (Nat.le_of_lt ready.bounds.1) ready.bounds.2,early,validU,go,appt⟩

end Dossier
end
end GSH.Mixed.Cold

