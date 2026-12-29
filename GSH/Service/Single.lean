module

public import GSH.Service.Genuine
public import GSH.Incidence.Copies

@[expose] public section

/-!
A left exposure encoded by an exact age or a residue.
No assumption on how far the actual cut lies from its
representative is made.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider Dispatch PacketSpec
open scoped Classical
noncomputable section
variable {A M V H Y E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g}
    {C : Code A M} {L : Nat}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
open Incidence
variable {U : Beacon.Tables p} {n b : Nat} {D : Beacon.Ports U n} {Aux : Type}
namespace Almanac
variable (F : Almanac T R s C L (Record D M V b Aux)) (S : Station K P)
    {t t' : Incidence.Program A M V D b Aux g.d} {i j a : Nat}
    {m : PortRef A M V D b Aux g.d}

structure Sufficient (W : Lens) (F : Almanac T R s C L (Record D M V b Aux)) : Prop where
  wide : W.cap g.d≤b
  large : 500*(s.R:Int)+3*g.d≤W.Y
  grid : F.P.program.S∣W.T
  signs : U.total∣W.T

variable {W : Lens} {F S} {y r q : Int} {c : Nat} {brief : Option Int}

structure ExposedU (W : Lens) (m : PortRef A M V D b Aux g.d)
    (c : Nat) (y q r : Int) (brief : Option Int) : Prop where
  angle : m.kind.left ∧ m.kind.right=false
  positive : 0<q
  short : q≤g.d
  known : W.picture y brief r
  stored : m.saved.y=some (W.display b q brief r)
  actual : (c:Int)=m.right-y*q
  margin : m.input+1≤c

namespace ExposedU
variable (e : ExposedU W m c y q r brief) (k : Sufficient W F)
include e

theorem uses : PortData.allowed m.data :=
  ⟨e.angle.1,e.angle.2,by change m.saved.y≠none;rw [e.stored];simp⟩

include k

theorem compressed : ∃ h, F.Represents m c h := by
  have w := e.known.within e.positive e.short k.wide
  have z := e.known.margin e.positive e.short k.wide
  have a := e.actual
  have l := e.margin
  have h : m.saved.atU m.right=m.right-span (some (W.display b q brief r)) := by
    rw [Record.atU,e.stored]
  have align : m.saved.atU m.right-(c:Int)=y*q-span (some (W.display b q brief r)) := by
    omega
  refine ⟨(m.saved.atU m.right).toNat,by omega,l,?_⟩
  rcases z with small|large
  · exact Or.inl (by omega)
  · have := k.large
    have upper : m.right≤(m.output:Int)+3*g.d := by unfold PortRef.right;omega
    right
    refine ⟨by omega,?_,by omega⟩
    rw [Int.toNat_of_nonneg (by omega),align]
    exact Int.dvd_trans k.grid (e.known.period e.positive e.short k.wide)

theorem same_row : EqAt U 0 c (m.saved.atU m.right) :=
  e.known.past e.positive e.short k.wide e.stored k.signs e.actual

theorem receipt {o : Dispatch.Out p M V}
    (wf : Tape.WellFormed L t) (yes : m.Known L t)
    (issued : East.read S (F.seam t c)=some o)
    (live : F.aim t c o.2<(F.line t).bound) :
    F.uData S t m.output=some o ∧ F.uFirst S t m.output=F.aim t c o.2 ∧
      F.uReady S t m.output := by
  obtain ⟨_,v⟩ := e.compressed k
  exact v.genuine wf yes e.uses issued live

end ExposedU
end Almanac
end
end GSH.Mixed.Cold
