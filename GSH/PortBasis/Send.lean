module

public import GSH.PortBasis.Stop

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


theorem Waiting.aligned (wait : Waiting J E u y S x) (can : Canonical u) :
    FirstGap (x++y) x.length := by
  rw [←wait.place,wait.arrived.canonical.add] at can
  exact (FirstGap.split ..).mpr can

structure Posting (J : Dispatching F) (E : Ledger F)
    (S : RegisterState A M V D b Aux g.d) (x y : Incidence.Program A M V D b Aux g.d)
    (i q j : Nat) (m₀ : Mandate p M V) (v₀ v₁ : V) : Prop where
  place : S.position (x++y) j=q
  event : S.Due J E (x++y) (i+1) j (newValue J (x++y) x.length j m₀ v₀ v₁)
  live : Arrived J E S (x++y)
  after : x.length≤j

namespace Posting
variable (e : Posting J E S x y i q j m₀ v₀ v₁)
include e

theorem terminal (laws : Laws T) (term : m₀.mode=Pay.Mode.terminalV) :
    S.resume J E x y v₀=v₁ := by rw [e.event.entered laws e.after,ite_eq_left term]

theorem ordinary (laws : Laws T) (ord : m₀.mode≠Pay.Mode.terminalV) :
    FirstGap (x++y) j ∧ Alive (F.changed (S.script (x++y))) q ∧
      Arrived J E (S.advance F (x++y) j m₀) ((x++y).drop j) ∧
      S.resume J E x y v₀=(S.advance F (x++y) j m₀).value J E ((x++y).drop j) v₁ := by
  have u := e.event.1.ordinary ord
  exact ⟨u.1,e.place ▸ u.2.2,e.live.paid e.event ord,by rw [e.event.entered laws e.after,ite_eq_right ord]⟩

end Posting

theorem Request.settle (e : Request J E S (x++y) a c i r q m₀ v₁)
    (laws : Laws T) (bt : LocalBasis J S (x++y) a x.length i v₀)
    (apply_ticket : ∀ j k, S.position (x++y) j=q → S.position (x++y) k=r →
      Scheduled J E S (x++y) a c i j k (expected J (S.script (x++y)) a r m₀ v₁)
        (newValue J (x++y) x.length j m₀ v₀ v₁) →
      S.Due J E (x++y) (i+1) j (newValue J (x++y) x.length j m₀ v₀ v₁)) :
    ∃ j, Posting J E S x y i q j m₀ v₀ v₁ := by
  obtain ⟨j,k,y₀,x₀,appt⟩ := e.actual laws bt
  have step : i≤k :=
    Nat.le_of_not_gt fun bad =>
      Nat.not_lt_of_ge appt.stage (e.launch ▸ point_strict S.past e.mark bad)
  exact ⟨j,y₀,apply_ticket j k y₀ x₀ appt,e.at_stage,
    Nat.le_trans bt.bound (Nat.le_trans step appt.reach.within.1)⟩

end Dossier
end
end GSH.Mixed.Cold

