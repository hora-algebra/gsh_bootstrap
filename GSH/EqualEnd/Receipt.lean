module

public import GSH.EqualEnd.Suffix
public import GSH.Service.Genuine

@[expose] public section

set_option autoImplicit false
namespace GSH.Fixture
noncomputable section
open Classical Mixed Mixed.PacketSpec Mixed.Cold
namespace EqualEnd
open Cove

open Geom Avoider Incidence
variable {A M V Aux : Type} {p : Param} {U : Beacon.Tables p} {n b d L : Nat}
    {D : Beacon.Ports U n} {T : Action A M V}

open Geom.Tape
open GSH.Dispatch GSH.Recall
variable {g : RawScale} {s : GSH.Sites.Scale} {R : Raw A g} {C : Code A M}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {E I : Type} {K : Dispatch.Service T p}
    {P : Pinning.Config E K.n K.τ}
    {S : Station K P} {num step : Int}
    {reg : Pilot.Registry I num S.F.N}
    {u v x t y r t' : Incidence.Program A M V D b Aux g.d}
    {a z c : PortRef A M V D b Aux g.d}
    {f : Frame A M (Record D M V b Aux) g.d}

variable {r₀ : Incidence.Program A M V D b Aux g.d}
    {f' : Frame A M (Record D M V b Aux) g.d}
    {i j h h' : Nat}

variable {o : Dispatch.Out p M V}


structure Receipt (F : Almanac T R s C L (Record D M V b Aux))
    (S : Station K P) (t : Incidence.Program A M V D b Aux g.d)
    (a : PortRef A M V D b Aux g.d) (o : Dispatch.Out p M V) : Prop where
  known : a.Known L t
  margin : (a.input:Int)<a.saved.atU a.right
  paid : F.uData S t a.output=some o
  ready : F.uReady S t a.output

namespace Receipt
variable (e : Receipt F S t a o)
include e

theorem used : PortData.allowed a.data := by
  obtain ⟨x,eq,v⟩ := (F.data_possible S e.ready.2.1).1
  rw [Almanac.closed_known e.known F.length_pos] at eq
  exact (Option.some.inj eq).symm ▸ v

theorem within : a.saved.atU a.right≤headAt t := by
  have q := (F.data_possible S e.ready.2.1).2.2
  rwa [Almanac.displace_known e.known F.length_pos,←a.representative] at q

theorem read (eq : a.saved.atU a.right=(h:Int)) :
    East.read S (F.seam t h)=some o := by
  have q := e.paid
  rwa [F.data_known S e.known e.used (by omega) e.within,eq,Int.toNat_natCast] at q

theorem live (eq : a.saved.atU a.right=(h:Int)) :
    F.aim t h o.2<(F.line t).bound := by
  refine Nat.lt_of_le_of_lt (search_mono _ _ ?_) e.ready.2.2
  have z := a.representative
  rw [Almanac.uSkip,Almanac.uBit,e.paid,Almanac.displace_known e.known F.length_pos]
  simp only [Option.map_some,Option.getD_some,Almanac.extra,Dispatch.bit,GSH.Sites.front]
  split <;> omega

theorem aim (eq : a.saved.atU a.right=(h:Int)) :
    F.uFirst S t a.output=F.aim t h o.2 := by
  have h₀ : F.Represents a h h := ⟨eq,by have := e.margin;omega,.inl rfl⟩
  exact Almanac.u_aim e.known eq e.paid (h₀.later e.ready.1 e.known (e.live eq)) (e.live eq)

end Receipt
end EqualEnd
end
end GSH.Fixture

