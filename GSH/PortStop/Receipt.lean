module

public import GSH.PortStop.Paid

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


open GSH.Bidding
variable {A₀ : Solicits p} {δ : Int}
  {W : Lens} {y₀ q₀ r₀ : Int} {brief : Option Int} {cut : Nat}

theorem PortIssue.hard_v (e : PortIssue J E S t a a i) (hard : a.kind.hard)
    (laws : Laws T) (claim : Balance J S t a i v₀)
    (enough : 22≤E.times.terminal) (typed : Archive.Typed E)
    (pre : Earlier A₀ E (S.script t) S.start.past S.first a.output δ)
    (ex : Almanac.ExposedV W a cut y₀ q₀ r₀ brief)
    (wide : Almanac.Sufficient W F) (west : A₀.left U (cut-δ)) :
    S.value J E t v₀=a.saved.right.now := by
  rw [e.hard_paid hard laws claim enough typed
    (pre.singleV typed e.valid e.opening ex wide west),PortRef.gain,ite_eq_left ex.angle.2]

theorem PortIssue.from_either (e : PortIssue J E S t a c i)
    (hard : c.kind.hard)
    (laws : Laws T) (claim : Balance J S t a i v₀)
    (enough : 22≤E.times.terminal) (typed : Archive.Typed E)
    (pre : Earlier A₀ E (S.script t) S.start.past S.first a.output δ)
    (user : (a.kind.left ∧ A₀.Wants (a.left-δ) a.saved.left) ∨
      (a=c ∧ Almanac.ExposedV W a cut y₀ q₀ r₀ brief ∧
      Almanac.Sufficient W F ∧ A₀.left U (cut-δ))) :
    S.value J E t v₀=c.gain T := by
  rcases user with ⟨left,x⟩|⟨rfl,ex,wide,west⟩
  · exact e.hard_u hard laws claim enough typed pre left x
  exact e.hard_paid hard laws claim enough typed
    (pre.singleV typed e.valid e.opening ex wide west)

end Dossier
end
end GSH.Mixed.Cold

