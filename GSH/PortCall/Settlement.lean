module

public import GSH.PortCall.Post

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


structure Settled (J : Dispatching F) (E : Ledger F)
    (S : RegisterState A M V D b Aux g.d) (t : Incidence.Program A M V D b Aux g.d)
    (i q j : Nat) (m₀ : Mandate p M V) (v₀ v₁ : V) : Prop where
  place : S.position t j=q
  event : S.Due J E t (i+1) j (valueAt J t j m₀ v₀ v₁)
  live : Arrived J E S t

namespace Settled

variable (e : Settled J E S t i q j m₀ v₀ v₁)
include e

theorem terminal (term : m₀.mode=Pay.Mode.terminalV) :
    S.value J E t v₀=v₁ := by rw [e.event.issued,ite_eq_left term]

theorem ordinary (ord : m₀.mode≠Pay.Mode.terminalV) :
    FirstGap t j ∧ Alive (F.changed (S.script t)) q ∧
      Arrived J E (S.advance F t j m₀) (t.drop j) ∧
      S.value J E t v₀=(S.advance F t j m₀).value J E (t.drop j) v₁ := by
  have u := e.event.1.ordinary ord
  exact ⟨u.1,e.place ▸ u.2.2,e.live.paid e.event ord,by rw [e.event.issued,ite_eq_right ord]⟩

end Settled

namespace Booked
variable (e : Booked J E S t a c i r q m₀ v₀ v₁)
include e

theorem settle (laws : Laws T)
    (apply_ticket : ∀ j k, S.position t j=q → S.position t k=r →
      Scheduled J E S t a c i j k (expected J (S.script t) a r m₀ v₁)
        (valueAt J t j m₀ v₀ v₁) →
      S.Due J E t (i+1) j (valueAt J t j m₀ v₀ v₁)) :
    ∃ j, Settled J E S t i q j m₀ v₀ v₁ := by
  obtain ⟨j,k,y,x,appt⟩ := e.actual laws
  exact ⟨j,y,apply_ticket j k y x appt,e.at_stage⟩

end Booked

end Dossier
end
end GSH.Mixed.Cold

