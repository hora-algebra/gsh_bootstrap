module

public import GSH.Mixed.Geom.RoleDebit

@[expose] public section

/-! The representative used by an entire later U lies within
the common suffix even when its finite offset is much larger than
the geometric clock unit. Thus all U readings are exactly equal. -/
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

open GSH.Dispatch
variable {E : Type} {K : Dispatch.Service T p}
    {P : Pinning.Config E K.n K.τ}
    {S : Station K P} {I : Type} {num step : Int}
    {reg : Pilot.Registry I num S.F.N}

namespace Late
variable (h : Late F t u x y)
include h


theorem seam (eq : i+y=i'+x) (lo : x≤i) :
    F.seam t i=F.seam u i' := by
  have v := h.suffix.grid (x:=i) (by have := F.P.nonnegative;omega)
  rw [show (i:Int)+((y:Int)-x)=i' by omega] at v
  unfold Almanac.seam Mix.Tiles.top
  rw [v]
  simp only [Mix.Tiles.Tile.move]
  omega

theorem relative (eq : i+y=i'+x) {m : Int} (lo : (x:Int)≤i+m) :
    Marked.relative F.seam m t i=Marked.relative F.seam m u i' := by
  have := h.size
  unfold Marked.relative
  split
  next a =>
    rw [ite_eq_left (by omega),h.seam (i':=((i':Int)+m).toNat) (by omega) (by omega)]
  rw [ite_eq_right (by omega)]

variable (S : Station K P) (size : b≤L) (old : a.Known L t) (new : a'.Known L u)
    (e : a.Shift a' x y) (pos : x<a.output)

include size old new e pos

theorem uData : F.uData S t a.output=F.uData S u a'.output := by
  have cut : Almanac.uTest (L:=L) t a.output=Almanac.uTest (L:=L) u a'.output := by
    simp only [Almanac.uTest,Almanac.closed_known old F.length_pos,
      Almanac.closed_known new F.length_pos,e.data]
  have lo : (x:Int)≤a.output+PortData.displacement a.data := by
    have := h.start old pos
    have := old.long
    have := PortData.range a.data
    omega
  rw [Almanac.uData,Almanac.uData,cut,Almanac.displace_known old F.length_pos,
    Almanac.displace_known new F.length_pos,h.relative e.output lo,e.data]

theorem uSkip : F.uSkip S t a.output=F.uSkip S u a'.output := by
  simp only [Almanac.uSkip,Almanac.uBit,h.uData S size old new e pos,
    Almanac.displace_known old F.length_pos,Almanac.displace_known new F.length_pos,e.data]

theorem uThreshold :
    a.output+F.uSkip S t a.output+y=a'.output+F.uSkip S u a'.output+x := by
  rw [h.uSkip S size old new e pos];have := e.output;omega

theorem uFirst : F.uFirst S t a.output+y=F.uFirst S u a'.output+x :=
  h.pick (h.uThreshold S size old new e pos) (by
    have := h.start old pos
    have := old.long
    have := F.space.long
    omega)

theorem uReady : F.uReady S t a.output ↔ F.uReady S u a'.output := by
  have e₀ := h.live (h.uFirst S size old new e pos)
  change F.uFirst S t a.output<(F.line t).bound ↔
    F.uFirst S u a'.output<(F.line u).bound at e₀
  simp only [Almanac.uReady,h.uData S size old new e pos,e₀,h.old,h.new]

end Late
end
end GSH.Mixed.Cold
