module

public import GSH.Assimilation.Tail
public import GSH.Service.Signs

@[expose] public section

set_option autoImplicit false
namespace GSH.Assimilation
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

open Mix.Period High
variable {a b a' b' i' j' n₂ : Nat} {w w' : Word A}
    {W : Control R} {o o' : Run A → Prior → Y} {P₀ : Pins W}
    {A₀ : Timeline T R s C L Y} {x₀ : A}
open Dispatch
variable {B₀ : Board K H Y g.d} {θ : Nat}

def apron (S : Station K P) := (10*S.F.N).toNat

structure Passage (F : Almanac T R s C L Y) (S : Station K P) (t : Tape A M Y g.d)
    (i j : Nat) : Prop where
  active : F.highOK S t i
  start : i≤j
  size : S.F.N.toNat≤g.d
  stop : j+apron S≤(F.line t).next i

structure Plain (F : Almanac T R s C L Y) (S : Station K P) (t : Tape A M Y g.d)
    (i j : Nat) : Prop extends Passage F S t i j where
  free : Clear T R t i (j+apron S)

theorem approach (ok : WellFormed L t)
    (high : HighOrigin P₀ w o (F.actual t ok) n a b n₂ i)
    (site : (F.actual t ok).Arrival i (W.coord w b) θ ((F.line t).next i))
    (small : S.F.N.toNat≤g.d) :
    Passage F S t i (W.coord w b) := by
  have l : i≤W.coord w b := high.endAt
  have c := (Nat.le_trans site.above site.visible.after)
  unfold GSH.Sites.front at c
  have := F.space.facts
  have := F.space.large
  have := (S.F.level (Nat.le_refl K.n))
  refine ⟨⟨ok,⟨high.live,high.site⟩,?_,site.visible.live,rfl⟩,l,small,?_⟩
  · unfold Station.widthAt
    omega
  unfold apron
  omega

theorem plain (ok : WellFormed L t)
    (high : HighOrigin P₀ w o (F.actual t ok) n a b n₂ i)
    (site : (F.actual t ok).Arrival i (W.coord w b) θ ((F.line t).next i))
    (small : S.F.N.toNat≤g.d)
    (start : W.coord w b+n<i+a)
    (marks : ∀ r, r≤W.coord w b → W.coord w b≤r+seamMargin W →
      (observed T R t r).2=none) :
    Plain F S t i (W.coord w b) := by
  refine ⟨approach ok high site small,?_⟩
  intro k lo hi
  by_cases seam : k≤W.coord w b ∧ W.coord w b≤k+seamMargin W
  · exact marks _ seam.1 seam.2
  have span : k+4*g.d≤W.coord w n₂ := by
    have := high.length
    have := g.thick
    have := g.positive
    have e := Nat.mul_le_mul_right g.d (show 1502≤1502*g.base by omega)
    unfold apron at hi
    omega
  have e := high.high.unchanged high.before high.after high.text
    (x:=k) (by omega) span (by omega)
  exact congrArg Prod.snd e

def elapsed (F : Almanac T R s C L Y) (t : Tape A M Y g.d) (i : Nat) : Int :=
  (F.line t).next i - (i:Int)

def total (F : Almanac T R s C L Y) (t : Tape A M Y g.d) (i : Nat) :=
  prod T (between t i ((F.line t).next i))

theorem issued (ok : F.highOK S t i) (B₀ : Board K H Y g.d) :
    F.steady S B₀ t i=S.issued (B₀.calls t i) (fromGap R.letter t i) (F.zeta t i)
      (elapsed F t i) (total F t i) := by
  rw [Almanac.steady,Almanac.highData,ite_eq_left ok,Option.getD_some,Almanac.compute]
  exact S.inspect_real _ _ ok.2.2.1 (F.inside ok.1 ok.2.2.2.1)

end
end GSH.Assimilation
