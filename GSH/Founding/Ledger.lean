module

public import GSH.Founding.Proofs
public import GSH.Founding.Revalidated

@[expose] public section

set_option autoImplicit false
namespace GSH.Founding
open GSH.Avoider GSH.Mix.Residues
open Mixed Mixed.PacketSpec Mixed.Cold GSH.Dispatch Terminal GSH.Necklaces
open scoped Classical
noncomputable section
variable {A M V E X : Type} {T : Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {L : Orbit.Lamp A} {a : Orbit.Factors L} {clock : Clock D a}
    {C : Equipment S D L.Q} {μ : Fixture.Products M}

open Geom GSH.Recall GSH.Incidence Hot Bulletin
variable {Aux : Type} {g : RawScale} {R : Raw A g}
    {s : GSH.Sites.Scale} {code : Code A M} {length b l d : Nat}
    {F : Almanac T R s code length (Record D M V b Aux)}
    {J : Dispatching F} {E₁ : Ledger F}

variable (J : Dispatching F) (ready : (reset F).Prompt J.S J.B)
    (L : Orbit.Lamp A) (Z : D.E.Coarse L.k) (near : Nat)

theorem same_booklet {Keys Origins : Type} {t u : Booklet p Keys Origins V}
    (a : t.size=u.size) (b : t.clock=u.clock) (c : t.notice=u.notice)
    (d : t.request=u.request) (e : t.defaultCharge=u.defaultCharge) : t=u := by
  cases t
  cases u
  cases a
  cases b
  cases c
  cases d
  cases e
  rfl

theorem cloned_book {Keys Origins : Type} :
    ((clone J ready).ledgerAt L Z near).book (K:=Keys) (Y:=Origins) =
    (J.ledgerAt L Z near).book (K:=Keys) (Y:=Origins) := by
  funext w t old req v
  refine same_booklet rfl rfl ?_ rfl rfl
  exact congrFun (congrFun (congrFun (cloned_notice J ready L Z near) w) t) old

theorem cloned_send (r : Roll D A M V Aux b g.d) :
    ((clone J ready).press ((clone J ready).ledgerAt L Z near) r.cap r.form).send =
    (J.press (J.ledgerAt L Z near) r.cap r.form).send := by
  funext k t
  simp only [Edition.send,Dispatching.press,cloned_pages,cloned_writer]
  rfl

theorem cloned_agenda (r : Roll D A M V Aux b g.d) :
    ((clone J ready).press ((clone J ready).ledgerAt L Z near) r.cap r.form).agenda =
    (J.press (J.ledgerAt L Z near) r.cap r.form).agenda := by
  unfold Edition.agenda
  rw [cloned_send,cloned_book]
  simp only [Dispatching.press,cloned_balance]
  rfl

end
end GSH.Founding
