module

public import GSH.High.Fixed

@[expose] public section

/-! Unilateral late trial tests. Only the intended tag of an
agreement must give a unique tuple on its compatible left contexts. -/
set_option autoImplicit false
namespace GSH.High
open GSH.Avoider GSH.Scan GSH.Mix.Keys GSH.Mix.Runs GSH.Mix.Period
open GSH.Mix

variable {A M V : Type} {n k i j : Nat} {τ u v x y a t r : Int} {p q : Tier}
    {s z : Step} {F : Frame n τ k} {Z : Markers A F} {f h : Line A} {w b : Path}

def EqualCaps (F : Frame n τ k) (j : Nat) (t u x y : Int) :=
  ∀ i, j≤i → i<n → cap (F.lev (i+1)) t-x=cap (F.lev (i+1)) u-y

structure Late (T : Action A M V) (Z : Markers A F) (D : Type) where
  check : Family n → Word A → D → Word A → Prop
  supply : ∀ {j : Family n} {f : Line A} {t w},
    j.late=true → Track Z f t w → SmallBefore F w j.h.val →
    (F.lev (j.h.val+1)).B≤3*(w (j.h.val+1)).raw →
    Pure F j f ∧
    ∃ (c : Word A) (d : D), (c.length:Int)<(F.lev (j.h.val+1)).d ∧
      ∀ x, F.band j x → check j c d (cut f 0 x) ∧
        ∀ (h : Line A) (u y : Int) (b : Path) (r : Int),
        F.band j y → Track Z h u b → check j c d (cut h 0 y) →
        EqualCaps F j.h.val t u x y → Aligned f h x y 0 (30*F.N) →
        10*F.N≤r → r≤25*F.N →
        tape (block T f) w n = tape (block T h) b n ∧
        last (block T f) (x+r) w n = last (block T h) (y+r) b n

def HasLate (T : Action A M V) (n l : Nat) :=
  ∃ D : Type, Nonempty D ∧ Listed D ∧ ∀ {k : Nat} {F : Frame n (Phases.product l) k}
    (Z : Markers A F), Nonempty (Late T Z D)
end GSH.High
