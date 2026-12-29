module

public import GSH.Mixed.Approach

@[expose] public section

/-!
Reading at a physical left and cancellation at payment, including
the discharged cases of §23. No assumption on inverses of products is
used. Addition need not commute for this part of the argument.
-/
set_option autoImplicit false
namespace GSH.Mixed
open GSH.Pay GSH.Control GSH.Avoider
open scoped Classical
noncomputable section

variable {α I K S M V X : Type} {T : Action α M V} {E : Engine I K S M V}
  {c d : Cursor K S} {P Q R : Mark K S V} {x y : V}
  {i j : I} {a : Answer K S} {o : Exit K S M V} {u v : M} {e : Effect M V}

def Onto (T : Action α M V) := ∀ x y, ∃ z, T.plus x z=y

theorem Onto.left (onto : Onto T) (y : V) : T.plus T.zero y=y := by
  obtain ⟨w,rfl⟩ := onto T.zero y
  rw [← T.assoc,T.origin]

theorem Onto.transport (onto : Onto T) (u : M) : T.act T.zero u=T.zero := by
  have h := T.distrib T.zero T.zero u
  rw [T.origin] at h
  obtain ⟨w,inv⟩ := onto (T.act T.zero u) T.zero
  calc
    _ = T.plus (T.act T.zero u) T.zero := (T.origin _).symm
    _ = T.plus (T.act T.zero u) (T.plus (T.act T.zero u) w) := congrArg _ inv.symm
    _ = T.zero := by rw [←T.assoc,←h,inv]

namespace Effect

/-- x at the claim point, v the literal or stamped product
from that point to the payment. u ends at the claim point,
which can precede the opening (e.g. §23.1 and §23.2). -/
def Nominal (T : Action α M V) (e : Effect M V) (u : M) (x y : V) :=
  ∃ v, e.mult=T.mul u v ∧ T.plus (T.act x v) e.add=y

theorem Nominal.cancel {z : V} (h : Nominal T e u x y) (reading : T.act z u=x) :
    e.read T z=y := by
  obtain ⟨v,prod,add⟩ := h
  unfold read
  rw [prod,←T.action,reading,add]

def TableRule (T : Action α M V) (e : Effect M V) (u : M)
    (x y : V) (part : M) (beta : M → V) :=
  (∃ v, e.mult=T.mul u (T.mul part v) ∧ e.add=beta v) ∧
  ∀ v, T.plus (T.act x (T.mul part v)) (beta v)=y

theorem TableRule.payment {part : M} {beta : M → V}
    (h : TableRule T e u x y part beta) : Nominal T e u x y := by
  obtain ⟨⟨v,m,b⟩,all⟩ := h
  refine ⟨_,m,?_⟩
  rw [b,all]

theorem discharged (onto : Onto T) (add : e.add=y) : e.read T T.zero=y := by
  unfold read
  rw [onto.transport,onto.left,add]
end Effect

namespace Engine

theorem award_edge (hit : E.pick P.toCursor=some (i,a))
    (next : E.resume a=Q.toCursor)
    (add : (E.paid P.state i).read T P.value=Q.value) :
    E.edge T P Q := by
  unfold edge
  rw [E.wins hit]
  exact ⟨congrArg some next,add.symm⟩

theorem idle_edge (miss : E.pick P.toCursor=none)
    (next : (E.fallback P.state).after=some Q.toCursor)
    (add : (E.fallback P.state).effect.read T P.value=Q.value) :
    E.edge T P Q := by
  unfold edge
  rw [E.noPay miss]
  exact ⟨next,add.symm⟩

abbrev book (E : Engine I K S M V) (P : Mark K S V) := E.board P.state

/-- Check the data through the physical left reading and
the remaining interval up to opening, on the ordinary prefix.
An earlier episode may have ended at this very reading. -/
structure AtClaim (E : Engine I K S M V) (T : Action α M V) (P : Mark K S V)
    (p : (E.book P).Profile X) (i : I) (u : M) (x : V) : Prop where
  reached : ∃ s, (E.book P).Quiet E.limits P.tape s ∧
    p.Approach s ((E.book P).E.beginAt i)
  value : T.act P.value u=x

namespace AtClaim
variable {p : (E.book P).Profile X} (h : E.AtClaim T P p i u x)
include h

theorem quiet : (E.book P).Quiet E.limits P.tape ((E.book P).E.beginAt i) := by
  obtain ⟨_,arrived,gap⟩ := h.reached
  exact gap.arrive arrived

theorem soft (launch : p.Launch E.limits P.tape i a)
    (price : Effect.Nominal T (E.paid P.state i) u x Q.value)
    (next : E.resume a=Q.toCursor) : E.edge T P Q :=
  award_edge (launch.forces h.quiet) next (price.cancel h.value)

theorem hard (closing : p.Hard i)
    (price : Effect.Nominal T (E.fallback P.state).effect u x Q.value)
    (next : (E.fallback P.state).after=some Q.toCursor) : E.edge T P Q :=
  idle_edge (closing.forces h.quiet) next (price.cancel h.value)
end AtClaim

end Engine
end
end GSH.Mixed
