module

public import GSH.Survey.Certify
public import GSH.Mixed.Geom.CleanRun

@[expose] public section

/-! A genuine primitive phase ending in its first mismatch. -/
set_option autoImplicit false
namespace GSH.Periods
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
open Survey Mix.Period
variable {X : Type} {f f' : High.Line A} {j' b' q' r' len cap : Nat} {m : Int}

structure Broken (T : Action A M V) (R : Raw A g)
    (t : Tape A M Y g.d) (j r q : Nat) (f : High.Line A) : Prop where
  run : CleanRun T R t j r q f
  long : j+q≤r
  broken : Tape.observed T R t r≠(f r,none)

namespace Broken
variable (d₀ : Broken T R t j r q f)
include d₀

theorem positive : 0<q := Int.ofNat_lt.mp d₀.run.least.1

theorem last : r≤headAt t :=
  d₀.run.inside (by have := d₀.positive;have := d₀.long;omega)

theorem departure (eq : j=i+b) : Departure T R t i b q r := by
  subst j
  have := d₀.positive
  have := d₀.long
  refine ⟨d₀.long,?_,?_,?_,d₀.last⟩
  · intro u l h
    rw [d₀.run.read _ l h]
  · intro u l h
    rw [d₀.run.read _ (by omega) h,d₀.run.read _ l (by omega),Int.natCast_add,d₀.run.least.2.1]
  rw [d₀.run.read (r-q) (by omega) (by omega)]
  have x := d₀.run.least.2.1 ((r-q:Nat):Int)
  rw [←Int.natCast_add,Nat.sub_add_cancel (by omega)] at x
  rw [←x]
  exact d₀.broken

theorem starts (d₁ : Broken T R t j' r' q' f')
    (reach : max j j'+q+q'≤min r r') : f=f' := by
  apply fine_wilf d₀.run.least.1 d₁.run.least.1 d₀.run.least.2.1 d₁.run.least.2.1
    (l:=(max j j':Nat)) (r:=(min r r':Nat)) (by omega)
  intro x l h
  have e := (d₀.run.read x.toNat (by omega) (by omega)).symm.trans
    (d₁.run.read _ (by omega) (by omega))
  rw [Int.toNat_of_nonneg (by omega)] at e
  exact (Prod.mk.inj e).1

theorem same (d₁ : Broken T R t j' r' q' f')
    (reach : max j j'+q+q'≤min r r') : f=f' ∧ q=q' ∧ r=r' := by
  have e := d₀.starts d₁ reach
  have p := Least.unique (a:=d₀.run.least) (b:=d₁.run.least) e
  subst f'
  refine ⟨rfl,by omega,?_⟩
  rcases Nat.lt_trichotomy r r' with lt|eq|gt
  · exact (d₀.broken (d₁.run.read _ (by omega) lt)).elim
  · exact eq
  exact (d₁.broken (d₀.run.read _ (by omega) gt)).elim

end Broken
end
end GSH.Periods
