module

public import GSH.Activity.Circle

@[expose] public section

/-! Full position period and its action on the true exposed
left incidence. The age stored in the record need not be exact. -/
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
open GSH.Recall
variable {d : Nat} {w v : Journal A M (Record D M V b Aux) g.d} {i j h r q z : Nat}
    {a c : PortRef A M V D b Aux g.d}
namespace Almanac
variable (F : Almanac T R s C L (Record D M V b Aux))
open Mix.Microscopic
variable {B : GSH.Orbit.Lamp A} (Z : D.E.Coarse B.k)
variable {F Z} {W : Lens} {m : PortRef A M V D b Aux g.d}
    {c₀ x : Nat} {t y q₀ v₀ : Int} {brief : Option Int}

structure Lit (W : Lens) (F : Almanac T R s C L (Record D M V b Aux))
    (B : GSH.Orbit.Lamp A) (Z : D.E.Coarse B.k)  : Prop extends Sufficient W F where
  window : B.k+(g.d:Int)≤500*(s.R:Int)
  exacts : D.order∣W.T
  rough : Z.order∣W.T

namespace Lit
variable (l : Lit W F B Z)
include l

theorem left_order : D.W.order∣W.T :=
  Int.dvd_trans (Int.dvd_trans
    (Int.dvd_trans (Int.dvd_mul_left ..) (Int.dvd_mul_right ..))
    (Int.dvd_mul_right ..)) l.exacts

theorem right_order : D.E.X.order∣W.T :=
  Int.dvd_trans (Int.dvd_trans (Int.dvd_mul_left ..) (Int.dvd_mul_right ..)) l.exacts

theorem micro_order : D.E.Y.order∣W.T :=
  Int.dvd_trans (Int.dvd_mul_left ..) l.exacts
end Lit

theorem local_period {u : Incidence.Program A M V D b Aux g.d}
    (yes : m.Known L u) (start : m.input+1≤c₀)
    (width : q₀=(m.data.val.q.val:Int)) (pos : 0<q₀) (a : A) :
    Mix.Runs.Local c₀ m.output q₀ (High.line a (letters u)) := by
  obtain ⟨l,f,r,k,i,j,h⟩ := yes
  have exact_q : q₀=(f.q.val:Int) := by rw [←h] at width;exact width
  intro b lo hi
  have per := k.valid.periodic a (b.toNat-headAt l) (Nat.zero_le _)
    (by unfold endAt at j;omega)
  rw [show b+q₀=(((b+q₀).toNat):Int) by omega,show b=(b.toNat:Int) by omega]
  have lab {n : Nat} := frame_label (g:=g) (u:=l) (f:=f) (v:=r) (t:=u) (i:=n) k.1 a
  rw [lab (n:=((b.toNat:Int)+q₀).toNat) (by omega) (by omega),lab (n:=b.toNat) (by omega) (by omega)]
  rw [show ((b.toNat:Int)+q₀).toNat-headAt l=b.toNat-headAt l+f.q.val by omega]
  exact per

namespace ExposedU
variable (e : ExposedU W m c₀ y q₀ v₀ brief)
    (l : Lit W F B Z) (ref : F.Represents m c₀ x)
include e ref

theorem same_gap : (x:Int)-c₀=y*q₀-span (some (W.display b q₀ brief v₀)) := by
  have z := ref.1
  rw [Record.atU,e.stored] at z
  have := e.actual
  omega

include l

theorem move : q₀∣(x:Int)-c₀ ∧ W.T∣(x:Int)-c₀ := by
  rw [e.same_gap ref]
  refine ⟨?_,e.known.period e.positive e.short l.wide⟩
  rw [e.known.letters e.positive e.short l.wide,←Int.sub_mul]
  exact Int.dvd_mul_left ..

end ExposedU
end Almanac
end
end GSH.Mixed.Cold
