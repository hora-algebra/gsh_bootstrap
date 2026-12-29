module

public import GSH.Mixed.Geom.PanelU

@[expose] public section

/-! Literal bounds on a stretch with no very long power. Formulating
them on letters permits changing epoch prefixes and dropping the tape
after a seal, without assuming any invariance of the marker sample. -/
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
variable {u v u' v' : Tape α M D g.d} {h cost center source : Nat}
  {W : Almanac T R s C L D}


def PowerBound (R : Raw α g) (t : Tape α M D g.d) (a b : Nat) :=
  ∀ i j : Nat, a≤i → j≤b → i+reserve g (4000*g.base)≤j →
    ¬ Low g.d i j (High.line R.letter (letters t))

theorem Straight.powerBound (fixed : Straight K w a b) (text : t=K.project w T y)
    (bare : Bare R w a b (4000*g.base)) :
    PowerBound R t (K.coord w a) (K.coord w b) := by
  intro i j lo hi room low
  unfold reserve at room
  have := g.positive
  have lt := fixed.fix b (show a≤b by
    by_cases v : a≤b
    · exact v
    have := (K.coord_mono w (show b≤a by omega)).1
    omega) (Nat.le_refl _)
  let x := i-K.coord w a+a
  let z := j-K.coord w a+a
  have l : a≤x := by unfold x;omega
  have h : z≤b := by unfold z;omega
  have := fixed.fix x l (show x≤b by unfold x;omega)
  have := fixed.fix z (show a≤z by unfold z;omega) h
  apply bare.no_low l h fixed.live (by unfold z x; omega)
  apply fixed.move_low text l h
  rwa [show K.coord w x=i by unfold x at *;omega,show K.coord w z=j by unfold z at *;omega]

namespace PowerBound

theorem sub (v : PowerBound R t a b) (left : a≤c) (right : n≤b) :
    PowerBound R t c n :=
  fun _ _ l r => v _ _ (Nat.le_trans left l) (Nat.le_trans r right)

theorem noPower (z : PowerBound R t a b) (align : s.g=g.d+1) (T : Action α M V) :
    GSH.Sites.NoPower s (observed T R t) (freeGuide _)
      (reserve g (4000*g.base)) a b := by
  intro p i pos small lo hi _ periods
  exact z _ _ lo hi (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ pos) _)
    (letters_low pos (by omega) periods)

theorem prepend (z : PowerBound R t a b) (v : Tape α M D g.d) :
    PowerBound R (v++t) (headAt v+a) (headAt v+b) := by
  rintro i j lo hi room ⟨q,f,pos,small,per,eq⟩
  have := g.positive
  unfold reserve at room
  refine z (i-headAt v) (j-headAt v) (by omega) (by omega) (by unfold reserve;omega)
    ⟨q,shift f (headAt v),pos,small,per.translate _,?_⟩
  intro n left right
  have p := eq (headAt v+n) (by omega) (by omega)
  unfold High.line at *
  rw [letters_append,List.getElem?_append_right (by unfold headAt at *;omega),
    show (↑(headAt v)+n).toNat-(letters v).length=n.toNat by unfold headAt at *;omega] at p
  exact p

theorem strip (z : PowerBound R (v++t) a b) (low : headAt v≤a) :
    PowerBound R t (a-headAt v) (b-headAt v) := by
  rintro i j lo hi room ⟨q,f,pos,small,per,eq⟩
  have := g.positive
  unfold reserve at room
  refine z (headAt v+i) (headAt v+j) (by omega) (by omega) (by unfold reserve;omega)
    ⟨q,shift f (-(headAt v:Int)),pos,small,per.translate _,?_⟩
  intro n left right
  have p := eq (-(headAt v:Int)+n) (by omega) (by omega)
  unfold High.line
  rw [letters_append,List.getElem?_append_right (by unfold headAt at *;omega),
    show n.toNat-(letters v).length=(-(headAt v:Int)+n).toNat by unfold headAt at *;omega]
  exact p

theorem first (z : PowerBound R (t++v) a b) (live : b≤headAt t) :
    PowerBound R t a b := by
  rintro i j lo hi room ⟨q,f,pos,small,per,eq⟩
  refine z i j lo hi room ⟨q,f,pos,small,per,?_⟩
  intro n left right
  unfold High.line
  rw [letters_append,List.getElem?_append_left (by unfold headAt at *;omega)]
  exact eq n left right

end PowerBound
end
end GSH.Mixed.Geom
