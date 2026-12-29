module

public import GSH.PortLamps.Template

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
    {hist : Replacement p} {m₀ : Mandate p M V}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {W : Lens} {y₀ q₀ r₀ : Int} {brief : Option Int}
    {cut : Nat} {t₀ : Int}


namespace PortFront
open PortLift Dossier PortProbe Bulletin PortPack
variable {v₀ v₁ v₂ : V} {rank : Rank p} {offer : Response p M V} {tag : Bool}
    {log base : Journal A M (Record D M V b Aux) g.d} {qd kd ka : Nat}
    {x₁ : Incidence.Program A M V D b Aux g.d} {post : Option Nat}

open GSH.Fixture GSH.Fixture.EqualEnd Mix.Microscopic
variable {d₀ d₁ : Int} {i' c₀ c₁ : Nat} {lam : D.E.Mark}

namespace LitU

theorem bound (W₀ : Timeline T R s C L (Record D M V b Aux))
    (small : B.Q≤s.g) (later : k+2*s.δ≤q)
    (ok : Alive W₀.line q) (nx : Next (Compass.ray B R.letter W₀.text) k t₀)
    (bare : Unmarked W₀.observed (k+20*s.R) (t₀+B.k).toNat) :
    t₀+B.k+10*g.d≤q := by
  apply Int.le_of_not_gt
  intro late
  have := W₀.space.room
  have := W₀.space.facts
  have := W₀.space.large
  obtain ⟨j,key,lo,hi,_⟩ := W₀.key ok.2 ok.1
  have clear : Unmarked W₀.observed j (j+20*s.g) := bare.inside (by omega) (by omega)
  have := Compass.by_key B small (Compass.literal_key T R key clear)
    (f:=High.line R.letter (letters W₀.text)) (by omega) nx
  omega

theorem clip (old : LitU F (B:=B) Z A₁ δ k t) (wf : WellFormed L t)
    (small : B.Q≤s.g) (later : k+2*s.δ≤q)
    (ok : Alive (F.line t) q) (past : SamePast t u q) :
    LitU F (B:=B) Z A₁ δ k u := by
  obtain ⟨m,ray,nx,clear,tag,keep⟩ := old.lit
  have hi := bound (F.actual t wf) small later ok nx clear
  refine ⟨old.read,_,ray,Compass.send B R.letter past nx (by omega) (by omega),
    ?_,tag,keep⟩
  intro j lo hi'
  rw [←past.observed T R (by omega)]
  exact clear _ lo hi'

end LitU

end PortFront
end
end GSH.Mixed.Cold

