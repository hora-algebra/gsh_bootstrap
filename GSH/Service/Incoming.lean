module

public import GSH.Service.Source

@[expose] public section

/-!
A right exposure also retains the ordinary, weak, and microscopic
positions in their original classes. Its numerical claim is read
only once at the beginning of the low interior.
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
variable {I : Type} {num : Int}
    (reg : Pilot.Registry I num S.F.N) (step : Int)
    {d : Nat} {c j' : Nat} {l : S.tag} {o : V}
variable {F S} {reg step} {W : Lens} {y q r : Int} {brief : Option Int}

structure ExposedV (W : Lens) (m : PortRef A M V D b Aux g.d)
    (c : Nat) (y q r : Int) (brief : Option Int) : Prop where
  angle : m.kind.left=false ∧ m.kind.right
  positive : 0<q
  short : q≤g.d
  known : W.picture y brief r
  stored : m.saved.x=some (W.display b q brief r)
  actual : (c:Int)=m.left+y*q
  margin : c≤m.output

namespace ExposedV
variable (e : ExposedV W m c y q r brief) (k : Sufficient W F)
include e k

theorem same_column : EqAt U 0 c (m.saved.atV m.left) :=
  e.known.forward e.positive e.short k.wide e.stored k.signs e.actual

theorem short_source (ready : West.Ready S s step) (size : b≤L)
    (wf : Tape.WellFormed L t) (yes : m.Known L t)
    (source : West.Names S reg step s (F.line t) c i l) {v : Int} (small : brief=some v) :
    F.vData S reg step t m.output=
      some (T.act (S.read l).1.claim (prod T (between t i (m.haltAt s)))) := by
  subst brief
  apply v_short ready wf yes source e.stored ⟨rfl,by omega⟩
  have a := e.known.letters e.positive e.short k.wide
  have z : y=v := e.known.2.2.1
  rw [e.actual]
  exact congrArg (m.left+·) (a.trans (congrArg (·*q) z.symm)).symm

omit k in
theorem long_source (reg : Pilot.Registry I num S.F.N) (step : Int)
    (wf : Tape.WellFormed L t) (yes : m.Known L t)
    (old : (F.line t).site i) (west : i≤c)
    {x : Origin b V} (large : brief=none)
    (record : m.saved.source=some x) (atCut : (i:Int)=m.left+x.offset) (near : -(s.δ:Int)≤x.offset) :
    F.vData S reg step t m.output=
      some (T.act x.claim (prod T (between t i (m.haltAt s)))) := by
  subst brief
  exact v_long reg step wf yes old (Nat.le_trans west e.margin) e.stored rfl record atCut near

end ExposedV
end Almanac
end
end GSH.Mixed.Cold
