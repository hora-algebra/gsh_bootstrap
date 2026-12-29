module

public import GSH.Mixed.Geom.SignedTests

@[expose] public section

/-! An unresolved crossing input can change ordered steps near
the seam, but cannot change a single literal past letter. -/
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


namespace Departure
variable (dep : Departure P w t T n a c) (text : t=K.project w T y)
  (guard : n+2*g.base*g.d≤a)
include dep text guard

theorem alphabet (i : Nat) (hi : i<c) :
    line R.letter (Tape.letters t) i=
      line R.letter (Tape.letters (K.westTape w a T y)) i := by
  rcases dep.classify text with past|⟨U,h⟩
  · exact Cold.Compass.agrees _ past i (by omega) (by omega)
  rw [h.eq]
  by_cases early : i<U.start
  · have past : SamePast t (U.left++plain (part w U.first a)) U.start :=
      ⟨U.left,_,_,U.text.trans (List.append_assoc ..),rfl,Nat.le_refl _⟩
    exact Cold.Compass.agrees _ past i (by omega) (by omega)
  exact h.same guard (by omega) hi

theorem words (pos : 0<c) (z : Int) (hi : z<c) :
    line R.letter (Tape.letters t) z=
    line R.letter (Tape.letters (K.westTape w a T y)) z := by
  have e := dep.alphabet text guard z.toNat (by omega)
  simpa only [line,Int.toNat_natCast] using e

theorem clipped_words (pos : 0<c) (z : Int) (hi : z<c) :
    line R.letter (Tape.letters t) z=
    line R.letter (Tape.letters (K.westTape (w.take a) a T y)) z := by
  have := Nat.le_mul_of_pos_right (2*g.base) g.positive
  rw [←(dep.shape.sight dep.balance.live dep.guard (by omega)).clipped]
  exact dep.words text guard pos z hi

end Departure
end
end GSH.Mixed.Geom
