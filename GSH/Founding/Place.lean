module

public import GSH.Founding.Delay
public import GSH.PortScale.Sizes
public import GSH.Cinder.Refinement

@[expose] public section

set_option autoImplicit false
namespace GSH.Founding
open GSH.Avoider GSH.Mix.Residues
open Mixed Mixed.PacketSpec Mixed.Cold GSH.Dispatch Terminal GSH.Necklaces
open scoped Classical
noncomputable section
variable {A M V E X : Type} {T : Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {L : Orbit.Lamp A} {a : Orbit.Factors L} {clock : Clock D a}
    {C : Equipment S D L.Q} {μ : Fixture.Products M}

open Geom GSH.Fixture Incidence Hot
variable {e : Fixture.Line C a} {k : Fixture.First e} {P : Area k} {length h : Nat}
    {Z : Type} {b c reserve : Nat} {k₁ : Fixture.First e} {r₁ : Fixture.Level k₁}
    {N : r₁.System Z c} {P₁ : Area k₁}

/-- All of this is chosen before the height of the top count and the
finite reader for long stretches. -/
structure Place (μ : Fixture.Products M) (clock : Clock D a) (P : Area k) (length : Nat) where
  ha : Listed A
  hv : Listed V
  laws : Laws T
  letter : A
  code : Geom.Code A M
  setup : Setup μ C clock
  sizes : Sizes μ P length
  long : 5*(e.scale.δ:Int)≤e.early.step

namespace Place

variable (box : Place μ clock P length)

theorem horizon (e : Fixture.Line C a) : 0<e.early.horizon := Int.mul_pos e.period.sp e.early.reg.positive

theorem span (e : Fixture.Line C a) : 2*e.early.d.toNat≤Startup.len e.early := by
  have := e.broad
  unfold Startup.len
  omega

abbrev Letters (k : Fixture.First e) := Highlights.Alphabet k e.scale k.cap

abbrev Paper (k : Fixture.First e) :=
  Roll D A M V (Material e.scale S k.ticks) k.cap e.early.d.toNat

def raw := minimal e.early.d.toNat (by have := e.positive;omega) box.letter L.raw

def initial : Almanac T box.raw e.scale box.code length (Letters k) :=
  Almanac.canonical T box.raw box.code (e.width box.sizes.range) box.ha ⟨_,K.mem⟩
    (Highlights.listed k e.scale k.cap box.hv) box.sizes.extended.grid

def actual (P₁ : Area k₁) (N : r₁.System Z c) (reserve : Nat) :
    Almanac T (P₁.chart N reserve box.letter) e.scale box.code length (Letters k) :=
  Almanac.canonical T (P₁.chart N reserve box.letter) box.code
    (e.width box.sizes.range) box.ha ⟨_,K.mem⟩
    (Highlights.listed k e.scale k.cap box.hv) box.sizes.extended.grid

theorem reset_actual (P₁ : Area k₁) (N : r₁.System Z c) (reserve : Nat) :
    reset (box.actual P₁ N reserve) = box.initial := rfl

end Place

end
end GSH.Founding
