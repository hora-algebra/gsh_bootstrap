module

public import GSH.Mixed.Geom.PowerBound

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

open Tape
variable {l m r : List (Run α)} {y : Run α → Prior → D}
  {U Z : Panel K w T t} {a b c n n₂ : Nat}
  {B Q X : Group α} {q : List (Group α)}

variable {G H : Run α} {d k : Nat} {w' w'' : Word α} {y' : Run α → Prior → D}
variable {P : Pins K} {e : Nat} {l' r' : List (Run α)}

variable {p' : Prior} {F' G' : Run α} {t' : Tape α M D g.d}
  {A' : Timeline T R s C L D} {U' : Panel K w' T t'} {z' : Nat}

open GSH.Mix.Runs GSH.Recall GSH.Mixed.Cold
variable {u v u' v' : Tape α M D g.d} {cost center source : Nat}
  {W : Almanac T R s C L D}



namespace TwinSuffix
variable (h : TwinSuffix T K w w' a b y y' t t')
include h

theorem from_seam (i : Nat) :
    High.line R.letter (letters t) (K.coord w a+i:Nat) =
    High.line R.letter (letters t') (K.coord w' b+i:Nat) := by
  by_cases pos : 0<i
  · rw [←signal_label T,←signal_label T]
    exact congrArg Prod.fst (h.observed pos)
  rw [show i=0 by omega,Nat.add_zero,Nat.add_zero]
  have := allowances g
  have := g.positive
  rw [(h.left.light.1.read h.left.text (Nat.le_refl _) (by omega)).2,
      (h.right.light.1.read h.right.text (Nat.le_refl _) (by omega)).2]
  exact h.slide.letter (by omega) (by omega)

theorem power (p₀ : PowerBound R t' (K.coord w' b) (K.coord w' b+n)) :
    PowerBound R t (K.coord w a) (K.coord w a+n) := by
  rintro i j lo hi room ⟨q,f,pos,small,per,eq⟩
  let x := K.coord w a
  let z := K.coord w' b
  have span : x≤i := lo
  have endAt : j≤x+n := hi
  refine p₀ (i-x+z) (j-x+z) (by unfold z;omega) (by change _≤z+n;omega)
    (by omega) ⟨q,shift f ((x:Int)-z),pos,small,per.translate _,?_⟩
  intro r start stop
  have old := eq ((x:Int)-z+r) (by omega) (by omega)
  have field := h.from_seam (r.toNat-z)
  change High.line R.letter (letters t) (x+(r.toNat-z):Nat) =
    High.line R.letter (letters t') (z+(r.toNat-z):Nat) at field
  rw [show ((x+(r.toNat-z):Nat):Int)=(x:Int)-z+r by omega,
    show ((z+(r.toNat-z):Nat):Int)=r by omega] at field
  rw [←field]
  exact old

end TwinSuffix
end
end GSH.Mixed.Geom
