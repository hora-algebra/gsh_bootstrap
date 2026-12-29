module

public import GSH.PortEast.Guide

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


namespace PortPack

open GSH.Beacon
variable {w' : Journal A M (Record D M V b Aux) g.d}
variable {a' z' : PortRef A M V D b Aux g.d} {i' j' k' : Nat}

namespace Landing
variable (e : Landing F w t r i l k)
include e

theorem raw_site (large : i+s.δ+250*s.R<j)
    (alive : Alive (F.changed w) j) (near : close F w m i j) :
    ∃ u, raw F t m k u ∧ (u:Int)+((l:Int)-k)=j := by
  let u := k+(j-l)
  have := F.space.facts
  have := e.enough
  have before : l≤j := by omega
  have eq : j+k=u+l := by dsimp [u];omega
  have site : (F.line (erase w)).site (l+(j-l))=(F.line t).site (k+(j-l)) :=
    e.later.suffix.shield.site (by omega)
  rw [show l+(j-l)=j by omega] at site
  have liv : u<F.stop t := (e.later.live eq).mp alive.1
  exact ⟨u,⟨⟨liv,site.symm.trans alive.2⟩,e.cover eq before near⟩,by omega⟩

theorem settled (kit : Equipped J E)
    (room : 3≤E.times.near) (att : Attend (F.changed w) j)
    (near : close F w m i j)
    (far : block (F.changed w) i+E.times.near<block (F.changed w) j) :
    ∃ u, raw F t m k u ∧ ColumnsAt U ((l:Int)-k) (E.voice.column t u)
      (E.voice.column (erase w) j) := by
  have hi := e.pending.spend F e.later.old e.early (i:=i) (j:=j) (k:=3) (by omega)
  have early : i≤j := Nat.le_of_not_gt (fun lo => by
    have := mono F w (Nat.le_of_lt lo)
    omega)
  have := (F.changed w).at_most s.δ early
  have := F.space.facts
  have := F.space.large
  have := e.enough
  obtain ⟨u,g,eq⟩ := e.raw_site (by omega) att.alive near
  have known := kit.stable e.later.symm (i:=u) (i':=j) (by omega) (by omega)
  exact ⟨u,g,known.signs.2⟩

theorem from_late (kit : Equipped J E) (room : 3≤E.times.near) (m : Nat) :
    Later E w t i k m ((l:Int)-k) where
  ok := e.later.old
  low _ := e.marked
  live _ := e.raw_site
  settled _ _ := e.settled kit room

end Landing

end PortPack

end
end GSH.Mixed.Cold

