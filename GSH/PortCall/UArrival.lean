module

public import GSH.PortCall.Horizon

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


def taskU (u : Response p M V) (r : Rank p) : Mandate p M V :=
  .high u.action (u.options r).goal

variable {offer : Response p M V} {tag : Bool} {rank : Rank p}

theorem activeU : (taskU offer rank).mode≠Pay.Mode.terminalV := by
  unfold taskU
  cases (offer.options rank).goal <;> nofun

theorem validU : (taskU offer rank).valid := by
  rw [taskU,HName.goal]
  split <;> trivial

namespace PortIssue

variable (e : PortIssue J E S t a a i)
    (ready : F.uTimely J.S (S.script t) a.output r)
    (named : (offer.options rank).applies (F.line (erase (S.script t))) s.δ r q)
include e ready

theorem high_request (open₀ : a.kind.hard=false) (west : a.kind.right=false)
    (request : F.uData J.S (erase (S.script t)) a.output=some (offer,tag))
    (address : F.uRank J.S (erase (S.script t)) a.output r=some rank)
    (fresh : (offer.options rank).fresh) :
    J.low (S.script t) a.output r=some
      (expected J (S.script t) a r (taskU offer rank) offer.y) := by
  rw [J.low_own e.opening,ite_eq_right (by rw [open₀];decide),ite_eq_right (by rw [west];decide),
      Almanac.askU,ite_eq_left ready,request,address,billU]
  simp only [Option.bind_some,ite_eq_left fresh]
  rfl

theorem goU (named : (offer.options rank).applies (F.line (erase (S.script t))) s.δ r q)
    (enough : E.times.near+E.times.delay≤(p.L.H+1)/2) :
    Departure F (S.script t) t (taskU offer rank) r q ∧
      Appointment E (S.script t) a a q (taskU offer rank) := by
  let Q := F.changed (S.script t)
  let name := offer.options rank
  have on : Attend Q r := ready.1.2.2.1
  have stage := Nat.le_trans (Nat.le_of_lt ready.bounds.1) ready.bounds.2
  have early := Nat.le_trans e.ordered stage
  have real : name.goal.points Q s.δ r False q := (current_goal early _).mpr named.2
  have hh : q<Q.bound ∧ block Q r+name.count.val≤block Q q := by
    apply walks name.count name.rank on (r:=s.δ)
    rw [HName.goal] at real
    cases f : name.rank <;> rw [f] at real <;> exact real
  have since : E.times.near+E.times.delay≤name.count.val := Nat.le_trans enough named.1
  have later : r<q := by
    apply Nat.lt_of_not_ge
    intro no
    have := Q.label_mono (f:=Q.pick 0) no
    have := E.times.lag
    unfold block at hh
    omega
  exact ⟨.inl ⟨on,later,on.alive,named.2,Aim.left_none rfl⟩,
    high_life e.valid early on named.2 ready.2.1,fun bad => (activeU bad).elim,
    fun _ => Nat.le_trans (Nat.add_le_add (Q.label_mono stage) since) hh.2⟩

include named in
theorem bookU (bt : Balance J S t a i v₀)
    (open₀ : a.kind.hard=false) (west : a.kind.right=false)
    (request : F.uData J.S (erase (S.script t)) a.output=some (offer,tag))
    (address : F.uRank J.S (erase (S.script t)) a.output r=some rank)
    (enough : E.times.near+E.times.delay≤(p.L.H+1)/2) :
    Booked J E S t a a i r q (taskU offer rank) v₀ offer.y := by
  have early : r≤headAt (S.script t) := by
    rw [←erase_head]
    exact F.inside e.valid ready.1.2.2.1.1
  obtain ⟨go,appt⟩ := e.goU ready named enough
  exact ⟨e,bt,e.high_request ready open₀ west request address named.1,
    Nat.le_trans (Nat.le_of_lt ready.bounds.1) ready.bounds.2,early,validU,go,appt⟩

end PortIssue

end Dossier
end
end GSH.Mixed.Cold

