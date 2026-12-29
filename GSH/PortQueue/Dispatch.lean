module

public import GSH.PortQueue.Open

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

open GSH.Beacon
open Mix.Residues
variable {u₀ : Start p M V} {σ : Echo U} {h : Replacement p}
    {d₀ : EarlierOrder p M V} {i₀ k₀ : Nat}


theorem Arc.join {X Y H : Type} {d : Nat}
    {f : Tape A M H d → Nat → Nat → X} {g₀ : Tape A M H d → Nat → Nat → Y}
    (a : Arc f) (b₀ : Arc g₀) (compat : X → Y → Prop) :
    Arc (fun t i j => ∃ k, i≤k ∧ k≤j ∧ compat (f t i k) (g₀ t k j)) := by
  apply (a.marks.tail.two b₀.marks.head compat).middle.congr
  intro x y z
  apply propext
  constructor
  · rintro ⟨v,w,rfl,yes⟩
    rw [←List.append_assoc x v w]
    rw [←List.append_assoc (x++v)] at yes
    exact ⟨headAt (x++v),by rw [head_advance];omega,by rw [head_advance (x++v)];omega,yes⟩
  · rintro ⟨k,l,u,p⟩
    rw [head_advance] at u
    obtain ⟨v,w,rfl,t⟩ := split_letters y (k-headAt x) (by omega)
    have e : k=headAt (x++v) := by rw [head_advance];omega
    subst k
    refine ⟨v,w,rfl,?_⟩
    rw [←List.append_assoc (x++v),List.append_assoc x v w]; exact p

namespace Queue

def countPanel (F : Almanac T R s C L (Record D M V b Aux))
    (d : EarlierOrder p M V) (w : Journal A M (Record D M V b Aux) g.d) (k q : Nat)
    (ask : Option (Ticket p M V)) :=
  Almanac.permitted L w ∧ ∃ o, ask=some o ∧ counting F w q k o d

theorem countArc (F : Almanac T R s C L (Record D M V b Aux))
    (d : EarlierOrder p M V) :
    Arc (countPanel F d) := by
  have available := F.recorded.attended.left.two (F.recorded.clock_age d.age.val) And
  apply (available.two (Arc.product T F.hm).erase
    (fun t z ask => t ∧ ∃ o : Ticket p M V, ask=some o ∧ d.terms.plan=some o.plan ∧
      d.debt=fun g => o.price (T.mul z g))).congr
  intro w i q _ _
  funext a
  apply propext
  constructor
  · rintro ⟨⟨⟨ok,live⟩,_,age⟩,o,eq,plan,cost⟩
    exact ⟨ok,o,eq,live,age,plan,cost⟩
  rintro ⟨ok,o,eq,live,age,plan,cost⟩
  exact ⟨⟨⟨ok,live⟩,ok,age⟩,o,eq,plan,cost⟩

def dispatch (J : Dispatching F) (d : EarlierOrder p M V)
    (w : Journal A M (Record D M V b Aux) g.d) (i q : Nat) :=
  ∃ k, i≤k ∧ k≤q ∧ countPanel F d w k q (J.all w i k)

theorem dispatchArc (J : Dispatching F) (d : EarlierOrder p M V) :
    Arc (dispatch J d) :=
  J.all_arc.join (countArc F d) (fun a b => b a)

end Queue

end
end GSH.Mixed.Cold

