module

public import GSH.EqualEnd.Receipt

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


namespace Receipt
variable (e : Receipt F S t a o)
include e

theorem past (eq : a.saved.atU a.right=(h:Int)) :
    h≤F.stop t := by
  have l : min (GSH.Sites.front s h (Dispatch.bit s o.2)) (F.line t).bound ≤ F.aim t h o.2 :=
    (search _ _ _).lower
  have live := e.live eq
  change h≤(F.line t).bound
  unfold GSH.Sites.front at l
  omega

theorem transfer (m : West a z) (seen : z.Known L t')
    (base : (z.input:Int)<z.saved.atU z.right)
    (x : a.saved.atU a.right=(i:Int)) (y : z.saved.atU z.right=(j:Int))
    (same : Boundary.Suffix F t t' i j) :
    Receipt F S t' z o ∧ F.uFirst S t a.output+j=F.uFirst S t' z.output+i := by
  have relation : F.aim t i o.2+j=F.aim t' j o.2+i :=
    Shield.offer_same (Dispatch.bit s o.2) same.shield
  have active : F.aim t' j o.2<(F.line t').bound := by
    have stop : (F.line t).bound+j=(F.line t').bound+i := same.shield.stop
    have := e.live x
    omega
  have current : F.Represents z j j := ⟨y,by omega,.inl rfl⟩
  have ok : PortData.allowed z.data := by
    obtain ⟨left,no,tick⟩ := e.used
    exact ⟨m.left.symm.trans left,m.right.symm.trans no,fun bad => tick (m.y.trans bad)⟩
  have issue := e.read x
  rw [seam same] at issue
  obtain ⟨paid,first,ready⟩ := current.genuine same.hb seen ok issue active
  exact ⟨⟨seen,base,paid,ready⟩,by rw [e.aim x,first];exact relation⟩

end Receipt
end EqualEnd
end
end GSH.Fixture

