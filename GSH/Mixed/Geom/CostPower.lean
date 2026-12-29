module

public import GSH.Mixed.Geom.Fulfilled
public import GSH.Mixed.Core.GuardCounts

@[expose] public section

/-! The raw arm guard implies a no-power assertion on the
observed tape. Projection to the first component discards
decorations for this implication. The guide may admit every
phase because the window here includes two full extra turns. -/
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

variable {beginAt origin target width pitch len : Nat} {f : Line α}

open GSH.Mix.Runs
open GSH.Recall
variable {cost : Nat}


def freeGuide (β : Type) : GSH.Sites.Alignment β := fun _ _ _ => True

theorem canonical (β : Type) (s : GSH.Sites.Scale) : GSH.Sites.Canonical s (freeGuide β) := by
  rintro h u v _ ⟨q,pos,short,per⟩
  exact ⟨q,u,pos,short,Nat.le_refl _,by omega,trivial,per⟩

theorem letters_low (pos : 0<pitch) (small : pitch≤g.d)
    (old : GSH.Sites.Per (observed T R t) i j pitch) :
    Low g.d i j (line R.letter (letters t)) := by
  let f := fun a : Nat => line R.letter (letters t) a
  have per : GSH.Sites.Per f i j pitch := by
    intro a l r
    exact ((signal_label T _ _ _).symm.trans (congrArg Prod.fst (old a l r))).trans
      (signal_label T _ _ _)
  refine ⟨pitch,shift (extension f i 0 pitch) (-(i:Int)),by omega,by omega,
    (extension_period f i 0 pitch).translate _,?_⟩
  intro z l h
  have eq := per_mod (i:=(z-i).toNat) pos per (by omega)
  unfold shift extension
  rw [Int.ofNat_zero,Int.add_zero,show -(i:Int)+z=((z-i).toNat:Int) by omega,
    ←Int.natCast_emod,Int.toNat_natCast,eq]
  unfold f
  rw [show ((i+(z-i).toNat:Nat):Int)=z by omega]

def reserve (g : RawScale) (k : Nat) := k*g.d+3*g.d

theorem Straight.noPower (fixed : Straight K w a b) (text : t=K.project w T y)
    (bare : Bare R w a b k) (align : s.g=g.d+1) :
    GSH.Sites.NoPower s (observed T R t) (freeGuide _)
      (reserve g k) (K.coord w a) (K.coord w b) := by
  intro p i pos small lo hi _ periods
  have lt := fixed.fix b (show a≤b by
    by_cases v : a≤b
    · exact v
    have := (K.coord_mono w (show b≤a by omega)).1
    have := Nat.le_mul_of_pos_right (reserve g k) pos
    have := g.positive
    unfold reserve at *
    omega) (Nat.le_refl _)
  let x := i-K.coord w a+a
  let z := x+reserve g k*p
  have l : a≤x := by unfold x;omega
  have h : z≤b := by unfold z x;omega
  have := fixed.fix x l (show x≤b by unfold z at h;omega)
  have := fixed.fix z (show a≤z by unfold z;omega) h
  apply bare.no_low l h fixed.live
  · have := Nat.le_mul_of_pos_right (reserve g k) pos
    unfold z reserve at *
    omega
  apply fixed.move_low text l h
  rw [show K.coord w x=i by unfold x at *;omega,
    show K.coord w z=i+reserve g k*p by unfold z x at *;omega]
  exact letters_low pos (by omega) periods

end
end GSH.Mixed.Geom
