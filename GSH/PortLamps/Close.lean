module

public import GSH.PortLamps.Rotate
public import GSH.PortLamps.Clip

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
open GSH.Settling
variable {ahead : Dispatch.Out p M V}
    {x' : Incidence.Program A M V D b Aux g.d}
    {f f' : Geom.Frame A M (Record D M V b Aux) g.d}

theorem clip_to (old : LitU F (B:=B) Z A₁ δ k t)
    (wf : WellFormed L t) (fin : F.Final)
    (small : B.Q≤s.g) (long : 1≤p.L.H)
    (past : SamePast t u q)
    (ticket : EqualEnd.Receipt F J.S u z ahead)
    (table : WindowOffer F u (F.uFirst J.S u z.output) q ahead post)
    (eq : z.saved.atU z.right=(k:Int)) :
    LitU F (B:=B) Z A₁ δ k u := by
  have charge := table.charge ticket.ready.1
  have pair := fin.shared ticket.ready.1 wf past.symm charge.1
  have alive : Alive (F.line t) q :=
    ⟨pair.other,(pair.same _ (Nat.le_refl _)).symm.trans charge.1.2⟩
  apply old.clip wf small _ alive past
  have x : k≤z.output+3*g.d := by
    obtain ⟨a,b⟩ := span.bounded z.saved.y
    have e := z.representative
    have g := (PortData.range z.data)
    omega
  have lo := (F.u_bound J.S ticket.ready).1
  have hi := table.later ticket.ready.1 long
  have later := charge.2
  have := F.space.facts
  have up := (F.line u).at_most s.δ (Nat.le_of_lt hi)
  have := Nat.mul_le_mul_right s.δ (show 1≤(p.L.H+1)/2 by omega)
  omega

end LitU

end PortFront
end
end GSH.Mixed.Cold

