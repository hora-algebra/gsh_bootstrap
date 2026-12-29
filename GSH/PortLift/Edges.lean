module

public import GSH.PortLift.Offer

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


namespace PortLift
open Dossier PortProbe Bulletin PortPack
variable {cap : AuditCap A M (Record D M V b Aux) g.d}
    {Y : Type} {ω : Incidence.Opening D V}
    {phi : AnswerKey p M V cap → Incidence.Program A M V D b Aux g.d →
      Incidence.Program A M V D b Aux g.d → Y}
    {get : Y → Header p M V (Survey D V)}
    {read : ((J.press E cap phi).agenda.queries L).Reader}

theorem far {t : Incidence.Program A M V D b Aux g.d}
    (ok : a.Known L t) (wide : Wide s g.d L) :
    0<a.haltAt s ∧ a.haltAt s<a.output := by
  have := wide.facts
  have := wide.large
  have := wide.long
  have := ok.long
  unfold PortRef.haltAt
  omega

theorem spent (arr : Arrived J E S t)
    (known : a.Known L (erase S.past++t)) :
    S.first≠a.haltAt s := by
  cases arr with
  | start => exact Nat.ne_of_lt (far known F.space).1
  | @paid S t i j d h due o =>
    rw [advance_first]
    rw [advance_erase,List.append_assoc,List.take_append_drop,
      ←Dossier.write_erase] at known
    intro eq
    have v := (due.1.ordinary o).2.2
    exact empty_interval (F:=F) known h.valid (Nat.le_of_eq eq.symm)
      (by rw [eq];exact (known.halt F.space).2) v.2

theorem edges (wait : Waiting J E u y S x) (known : a.Known L (u++y))
    (endAt : headAt u=a.haltAt s) : x≠[] ∧ y≠[] := by
  constructor
  · rintro rfl
    rw [←wait.place,List.append_nil] at known endAt
    exact spent wait.arrived known ((erase_head _).symm.trans endAt)
  rintro rfl
  rw [List.append_nil] at known
  have := known.long.2.1
  have := (far known F.space).2
  omega

theorem ProtectedBy.checked (guard : ProtectedBy read get (read.C.act u) a.saved.left)
    (cover : Covered J E cap) (decode : Accurate cap (Permit E l) phi get)
    (wait : Waiting J E u y S x) (known : a.Known L (u++y))
    (endAt : headAt u=a.haltAt s) :
    ∃ A₀ : Solicits p, Earlier A₀ E (S.script (x++y)) S.start.past S.first a.output 0 ∧
      A₀.Before F 0 l E.radius (S.script (x++y)) a ∧ A₀.Wants (a.left-0) a.saved.left := by
  obtain ⟨p₀,p₁⟩ := edges wait known endAt
  have h := guard.permit cover decode wait p₀ p₁
  rw [endAt] at h
  exact h.requests (by rw [wait.script];exact known)

end PortLift
end
end GSH.Mixed.Cold

