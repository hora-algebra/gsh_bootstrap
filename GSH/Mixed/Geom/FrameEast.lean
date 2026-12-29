module

public import GSH.Mixed.Geom.FrameTail

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section

variable {α M V Aux : Type} {p : Param} {U : GSH.Beacon.Tables p} {n b L : Nat}
  {D : GSH.Beacon.Ports U n} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {F : Almanac T R s C L (Record D M V b Aux)}
  {a a' c c' z z' : PortRef α M V D b Aux g.d}
  {t u v w l r : Incidence.Program α M V D b Aux g.d}
  {x y i j k q h₀ d i' j' : Nat}

theorem PortRef.Shift.exposed {lens : Lens} {b₀ r₀ q₀ : Int} {brief : Option Int}
    (e : a.Shift a' x y) (ex : Almanac.ExposedV lens a i b₀ q₀ r₀ brief)
    (pos : i+y=i'+x) : Almanac.ExposedV lens a' i' b₀ q₀ r₀ brief := by
  refine ⟨by rw [←e.kind];exact ex.angle,ex.positive,ex.short,ex.known,
    by rw [←e.saved];exact ex.stored,?_,?_⟩
  · have := ex.actual
    rw [e.left]
    omega
  · have := ex.margin
    have t := e.output
    omega

end
end GSH.Mixed.Cold

