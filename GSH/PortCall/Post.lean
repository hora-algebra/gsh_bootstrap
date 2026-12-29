module

public import GSH.PortCall.UArrival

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



def Usable (F : Almanac T R s C L (Record D M V b Aux))
    (w : Journal A M (Record D M V b Aux) g.d) (q r : Nat) :=
  p.L.R≤r ∧ ∃ i x, i≤q ∧ AtAge (F.changed w) i q r ∧ F.readPost (erase w) i=some x

theorem Usable.obtained (e : Usable F w q r) (ok : Almanac.permitted L w)
    (small : r<p.L.d) : (F.newer w q r).isSome := by
  obtain ⟨_,_,_,low,age,value⟩ := e
  rw [Almanac.newer_visit ok low age small,value]
  rfl

variable {offer : Response p M V} {rank : Rank p}
theorem whole_age (ok : Almanac.permitted L (S.script t))
    (early : S.first≤r) (attend : Attend (F.changed (S.script t)) r)
    {name : HName p}
    (yes : name.applies (F.line (erase (S.script t))) s.δ r (S.position t j)) :
    S.span F t j=p.L.d := by
  let Q := F.changed (S.script t)
  have a : name.goal.points Q s.δ r False (S.position t j) := (current_goal early _).mpr yes.2
  have h : block Q r+name.count.val≤block Q (S.position t j) := by
    apply (walks name.count name.rank attend (r:=s.δ) (q:=S.position t j) _).2
    rw [HName.goal] at a
    cases f : name.rank <;> rw [f] at a <;> exact a
  rw [span,capElapsed,ite_eq_left ok,Nat.min_eq_left]
  have e : block Q S.first≤block Q r := Q.label_mono early
  have := p.L.veryLong
  have n : (p.L.H+1)/2≤name.count.val := yes.1
  change p.L.d≤elapsed Q S.first (S.position t j)
  unfold elapsed
  omega

theorem paymentU
    (ok : Almanac.permitted L (S.script t)) (age : S.span F t j=p.L.d)
    (fromPost : (offer.options rank).rank=none →
      Usable F (S.script t) (S.position t j) offer.action.post.age) :
    S.admitted F t j (taskU offer rank) := by
  have long := Nat.lt_trans p.L.age p.L.window
  rw [admitted,aperture,uncut,age,taskU,HName.goal]
  cases g : (offer.options rank).rank with
  | none =>
    have m := fromPost g
    have hi := offer.action.post.age.isLt
    have e := m.obtained ok hi
    simp only [Mandate.mode,Pay.Mode.ready,Pay.Mode.width,long,decide_true,Bool.true_and]
    rw [Pay.Tape.lookup,ite_eq_left ⟨m.1,hi⟩,Pay.Tape.cut,ite_eq_left (Nat.lt_min.mpr ⟨hi,Nat.lt_succ_self _⟩),
      Pay.Tape.advance,ite_eq_left hi]
    exact e
  | some z => exact decide_eq_true long


end Dossier
end
end GSH.Mixed.Cold

