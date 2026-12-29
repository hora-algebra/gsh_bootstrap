module

public import GSH.PortPaper.Launch
public import GSH.Mixed.Superseded
public import GSH.Mixed.Geom.WindowRank
public import GSH.PortCharts.Offset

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


namespace PortFront
open PortLift Dossier PortProbe Bulletin PortPack
variable {v₀ v₁ v₂ : V} {rank : Rank p} {offer : Response p M V} {tag : Bool}
    {log base : Journal A M (Record D M V b Aux) g.d} {qd kd ka : Nat}
    {x₁ : Incidence.Program A M V D b Aux g.d} {post : Option Nat}

structure Route (F : Almanac T R s C L (Record D M V b Aux))
    (log : Journal A M (Record D M V b Aux) g.d) (qd : Nat)
    (S : RegisterState A M V D b Aux g.d)
    (t : Incidence.Program A M V D b Aux g.d) (q kd ka : Nat) : Prop where
  later : Late F (erase log) (erase (S.script t)) kd ka
  past : S.first≤ka
  eq : qd+ka=q+kd
  far : (F.line (erase log)).clock s.δ kd + lead p s.δ ≤
    (F.line (erase log)).clock s.δ qd

theorem Route.at_cut (route : Route F log qd S t q kd ka)
    (at₀ : S.position t j=q) (first : FirstGap t j) :
    Arriving F log qd S t j kd ka :=
  ⟨first,route.later,route.past,at₀ ▸ route.eq,route.far⟩

structure LitU (F : Almanac T R s C L (Record D M V b Aux))
    (Z : D.E.Coarse B.k) (A₁ : Solicits p) (δ : Int) (cut : Nat)
    (t : Incidence.Program A M V D b Aux g.d) : Prop where
  read : A₁.right U (cut-δ)
  lit : ∃ t₀ l,
      Mix.Microscopic.Next (Compass.ray B R.letter t) cut t₀ ∧
      Unmarked (Tape.observed T R t) (cut+20*s.R) (t₀+B.k).toNat ∧
      Almanac.Tag (B:=B) (D:=D) Z s.δ cut t₀ l ∧
      ∀ x, A₁.later x → l.1.sees (x-(cut-δ))

end PortFront
end
end GSH.Mixed.Cold

