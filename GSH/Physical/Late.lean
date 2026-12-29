module

public import GSH.Physical.Frame

@[expose] public section

/-!
A late trial with a fixed guard offset. The certificate and
finite prefix datum are independent even of the offset.
-/
set_option autoImplicit false
namespace GSH.Physical
open GSH.Scan GSH.Avoider
variable {A M V : Type} {n k : Nat} {τ : Int} {F : High.Frame n τ k}

structure Late (T : Action A M V) (Z : High.Markers A F) (D : Type) where
  check : High.Family n → Int → Word A → D → Word A → Prop
  supply : ∀ {j : High.Family n} {f : High.Line A} {t w},
    j.late=true → High.Track Z f t w → High.SmallBefore F w j.h.val →
    (F.lev (j.h.val+1)).B≤3*(w (j.h.val+1)).raw →
    ∃ (c : Word A) (d : D), (c.length:Int)<(F.lev (j.h.val+1)).d ∧
      ∀ o x, Band F j o x → check j o c d (High.cut f 0 x) ∧
        ∀ (h : High.Line A) (u y : Int) (b : Path) (r : Int),
        Band F j o y → High.Track Z h u b → check j o c d (High.cut h 0 y) →
        High.EqualCaps F j.h.val t u x y → High.Aligned f h x y 0 (30*F.N) →
        10*F.N≤r → r≤24*F.N →
        tape (High.block T f) w n = tape (High.block T h) b n ∧
        last (High.block T f) (x+r) w n = last (High.block T h) (y+r) b n ∧
        ∀ i, j.h.val≤i → i<n → (w (i+1)).raw+(y-x)=(b (i+1)).raw

def HasLate (T : Action A M V) (n l : Nat) :=
  ∃ D : Type, Nonempty D ∧ Listed D ∧ ∀ {k : Nat} {F : High.Frame n (Mix.Phases.product l) k}
    (Z : High.Markers A F), Nonempty (Late T Z D)

end GSH.Physical
