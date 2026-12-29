module

public import GSH.Mixed.Geom.SightScope
public import GSH.Boundary.Right

@[expose] public section

/-! One-sided inspection transfers across a true suffix at
every positive distance. Literal words can additionally use
the common letter at distance zero. -/
set_option autoImplicit false
namespace GSH.Boundary
open Startup
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j q r k z n : Nat} {F : Almanac T R s C L Y}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P} {t u : Tape A M Y g.d}
    {x y e : Int}
variable {b a : Nat}
open GSH.Survey
variable {area : Nat} {W : Control R} {w : Word A} {o : Run A → Prior → Y}
    {U : Panel W w T t}
open Dispatch Terminal
variable {J I Z : Type} {a₀ : Beacon.Tables p} {l₀ c₀ : Nat}
    {D : Beacon.Ports a₀ l₀} {γ : Orbit.Lamp A}
    {C₀ : Necklaces.Equipment S D γ.Q} {π : CountClock.Plan J H S.tag}
    {N : CountClock.Machine π I Z c₀} {B : Circuit γ C₀ N} {ρ : CountClock.Pitch π}
    {j₀ u₀ : Int} {E₀ : Terminal.Early γ C₀}
variable {ν : Int} {f : High.Line A} {table : Y → Intervals.Table s S}
variable {c : Sample A M Y s g} {v : Terminal.Survey A}
open Mix.Tiles

open High Mix.Period
variable {window origin : Nat} {proof : WellFormed L t} {G : Run A}
    {later₀ : Int} {P₀ : Pins W}

variable {off x' r₀ r₁ : Int} {f' : Line A} {h : Suffix F t u a b}


namespace Suffix
variable (sides : Suffix F t u a b)
include sides

theorem alive (after : (a:Int)≤x) (pos : x+b=x'+a) :
    aliveAt t x ↔ aliveAt u x' := by
  have eq : headAt t+b=headAt u+a := sides.shield.full
  unfold aliveAt
  omega

theorem saw (after : (a:Int)<x) (pos : x+b=x'+a) :
    observed T R t x.toNat=observed T R u x'.toNat := by
  let n := (x-a).toNat
  rw [show x.toNat=a+n by unfold n;omega,show x'.toNat=b+n by unfold n;omega]
  exact sides.seen n (by unfold n;omega)

theorem plain (after : (a:Int)<x) (pos : x+b=x'+a) :
    plainAt T R t x ↔ plainAt T R u x' := by
  unfold plainAt
  rw [sides.saw after pos,and_iff_right (show 0≤x by omega),and_iff_right (show 0≤x' by omega)]

theorem reads (after : (a:Int)<x) (pos : x+b=x'+a) :
    line R.letter (letters t) x=line R.letter (letters u) x' := by
  have e := congrArg Prod.fst (sides.saw after pos)
  change (Tape.signal T R.letter t _).1=(Tape.signal T R.letter u _).1 at e
  rw [signal_label,signal_label,Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega)] at e
  exact e

theorem all (first : line R.letter (letters t) a=line R.letter (letters u) b)
    (after : (a:Int)≤x) (pos : x+b=x'+a) :
    line R.letter (letters t) x=line R.letter (letters u) x' := by
  by_cases eq : x=(a:Int)
  · rwa [eq,show x'=(b:Int) by omega]
  exact sides.reads (by omega) pos

theorem sight (after : (a:Int)<x) (pos : x+b=x'+a)
    (last : r₀+b=r₁+a)
    (wide : 0≤later₀)
    (see : Circuit.Sight (line R.letter (letters t)) (plainAt T R t) x later₀ ρ f r₀) :
    Circuit.Sight (line R.letter (letters u)) (plainAt T R u)
      x' later₀ ρ (shift f ((a:Int)-b)) r₁ := by
  have := see.long
  refine ⟨shifted_least see.least _,by omega,?_,?_,?_⟩
  · intro z l h
    exact (sides.reads (x:=a-(b:Int)+z) (x':=z) (by omega) (by omega)).symm.trans
      (see.word _ (by omega) (by omega))
  · intro z l h
    exact (sides.plain (x:=a-(b:Int)+z) (x':=z) (by omega) (by omega)).mp
      (see.clean _ (by omega) (by omega))
  intro live eq
  apply see.stop ((sides.plain (by omega) last).mpr live)
  rw [sides.reads (by omega) last,eq,shift,show (a:Int)-b+r₁=r₀ by omega]

end Suffix
end
end GSH.Boundary
