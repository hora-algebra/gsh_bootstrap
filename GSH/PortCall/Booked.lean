module

public import GSH.PortCall.Aim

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



def expected (J : Dispatching F) (w : Journal A M (Record D M V b Aux) g.d)
    (a : PortRef A M V D b Aux g.d) (r : Nat) (m₀ : Mandate p M V) (v₁ : V) :
    Ticket p M V :=
  ⟨m₀,settleDebt J.K (F.debit J.S J.reg J.step (erase w) a.output) v₁
    (prod T (between (erase w) a.output r))⟩

def valueAt (J : Dispatching F) (t : Incidence.Program A M V D b Aux g.d)
    (j : Nat) (m₀ : Mandate p M V) (v₀ v₁ : V) : Bid p M V :=
  ⟨m₀,J.K.B.correct (T.act v₀ (prod T (t.take j))) v₁⟩

structure Booked (J : Dispatching F) (E : Ledger F)
    (S : RegisterState A M V D b Aux g.d) (t : Incidence.Program A M V D b Aux g.d)
    (a c : PortRef A M V D b Aux g.d) (i r q : Nat) (m₀ : Mandate p M V) (v₀ v₁ : V) : Prop
    extends PortIssue J E S t a c i where
  balance_ok : Balance J S t a i v₀
  request : J.low (S.script t) a.output r=some (expected J (S.script t) a r m₀ v₁)
  position_ok : a.output≤r
  early : r≤headAt (S.script t)
  suitable : m₀.valid
  departure : Departure F (S.script t) t m₀ r q
  appointment : Appointment E (S.script t) a c q m₀

namespace Booked
variable (e : Booked J E S t a c i r q m₀ v₀ v₁)
include e

theorem actual (laws : Laws T) :
    ∃ j k, S.position t j=q ∧ S.position t k=r ∧ Scheduled J E S t a c i j k
      (expected J (S.script t) a r m₀ v₁) (valueAt J t j m₀ v₀ v₁) := by
  let o := expected J (S.script t) a r m₀ v₁
  obtain ⟨j,k,y,x,go⟩ := e.toPortIssue.enact (o:=o) e.suitable e.position_ok e.early e.departure
  have stage : a.output≤S.position t k := x ▸ e.position_ok
  refine ⟨j,k,y,x,e.toPortIssue,by rw [x];exact e.request,stage,go,?_,?_⟩
  · rw [Almanac.payoff,valueAt,expected,←x]
    exact congrArg (Bid.mk m₀) (e.toPortIssue.charge laws e.balance_ok stage go.2.2.1
      go.within.1 v₁)
  rw [y];exact e.appointment

end Booked

theorem Due.issued (e : S.Due J E t i j (valueAt J t j m₀ v₀ v₁)) :
    S.value J E t v₀=
      if m₀.mode=Pay.Mode.terminalV then v₁
      else (S.advance F t j m₀).value J E (t.drop j) v₁ := by
  rw [e.value]
  simp only [valueAt,levy,J.K.B.cancels]


end Dossier
end
end GSH.Mixed.Cold

