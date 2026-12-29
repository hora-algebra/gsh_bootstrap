module

public import GSH.PortLists.Counterparty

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


namespace Dossier.Scheduled
variable (e : Scheduled J E S t a a i j k o d)
    (typed : Archive.Typed E)
    (pre : Earlier A₀ E (S.script t) S.start.past S.first a.output δ)
    (post : Subsequent A₁ E (S.script t) a.output (S.position t j) d.plan δ')
    (calibrated : E.pilot=F.pilots (B:=B) Z r)
    (wide : Almanac.Lit W F B Z)
    (before : d.plan.mode≠Pay.Mode.terminalV →
      A₀.Before F δ r E.radius (S.script t) a)
    (after : d.plan.mode≠Pay.Mode.terminalV →
      A₁.After F δ' r E.radius (S.script t) a)
include e typed pre post calibrated wide before after

theorem singleV
    (ex : Almanac.ExposedV W a cut y₀ q₀ r₀ brief)
    (west : A₀.left U (cut-δ))
    (earlier : d.plan.mode≠Pay.Mode.terminalV → ∃ i l,
      F.Prev (S.script t) a.output i ∧
      D.W.hitY ((cut-δ)-(i-δ)) l ∧
      ∀ x, A₀.prior x → l.1.sees (cut-δ-x))
    (give : A₁.Gives (a.right-δ') a.saved.right) :
    S.Due J E t (i+1) j d := by
  have mine := e.checked (pre.singleV typed e.toPortIssue.valid e.opening ex wide.toSufficient west)
  apply mine.reaches e.appointment typed post ex.angle.2 give
  intro u
  rw [calibrated]
  obtain ⟨_,l,k,x,v⟩ := earlier u
  exact Solicits.from_high cut (mine.allowed e.appointment u) ex wide
    (before u) (after u) k west l x v give

theorem singleU
    (ex : Almanac.ExposedU W a cut y₀ q₀ r₀ brief)
    (want : A₀.Wants (a.left-δ) a.saved.left)
    (east : A₁.right U (cut-δ'))
    (period : q₀=(a.data.val.q.val:Int)) (small : B.Q≤s.g)
    (enough : 1≤E.radius)
    (light : d.plan.mode≠Pay.Mode.terminalV → ∃ t₀ l,
      Mix.Microscopic.Next (Compass.ray B R.letter (erase (S.script t))) cut t₀ ∧
      Unmarked (Tape.observed T R (erase (S.script t))) (cut+20*s.R) (t₀+B.k).toNat ∧
      Almanac.Tag (B:=B) (D:=D) Z s.δ cut t₀ l ∧
      ∀ x, A₁.later x → l.1.sees (x-(cut-δ')))
    (funds : S.admitted F t j d.plan) :
    S.Due J E t (i+1) j d := by
  have mine := e.sender typed pre ex.angle.1 want
  apply mine.due typed _ (post.singleU ex wide.toSufficient east) funds
  apply mine.onTime e.appointment
  intro u
  rw [calibrated]
  obtain ⟨_,l,n,o,ad,pr⟩ := light u
  exact Solicits.to_high cut (mine.allowed e.appointment u) ex wide
    (before u) (after u) want east period small (Cold.Pending.clear S.past t)
    e.toPortIssue.ordered enough n o l ad pr

end Dossier.Scheduled

end
end GSH.Mixed.Cold

