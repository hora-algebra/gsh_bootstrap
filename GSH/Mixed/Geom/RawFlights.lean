module

public import GSH.Mixed.Geom.OpenLane

@[expose] public section

/-! Pulling the signed clock conditions of the spare through
the linear interval, in both the ordinary and shifted families. -/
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


namespace Corridor
variable (h : Corridor R w a b) (text : t=K.project w T y)
include h text

theorem clean (lo : a+g.d≤c) (hi : c≤b)
    (ok : P.lamp.clean (line R.letter (letters t)) (K.coord w c)) :
    P.lamp.clean (line R.letter w) c := by
  have := P.period
  have := K.small
  have := P.lamp.look
  have := P.lamp.bp
  have l := (h.straight text).fix c (by omega) hi
  let p := (c:Int)-K.coord w c
  have same : Same (K.coord w a) (K.coord w c)
      (shift (line R.letter w) p) (line R.letter (letters t)) := by
    intro z low high
    have e := h.review text (i:=a) (n:=c-a) (Nat.le_refl _) (by omega)
    unfold shift p
    exact e.same _ _ (by omega) (by omega) (by omega)
  have e := P.lamp.pastValid same (by omega) ok
  have m := GSH.Orbit.Lamp.clean_move e
  rwa [show p+K.coord w c=(c:Int) by unfold p;omega] at m

theorem tests {j : Int} (lo : a+g.d≤c) (hi : c+5*g.d≤b) (margin : 0≤j)
    (ok : P.lamp.tests g.d j (line R.letter (letters t)) (K.coord w c)) :
    P.lamp.tests g.d 0 (line R.letter w) c := by
  have e := (h.review text (i:=c) (n:=5*g.d) (by omega) hi).symm
  refine ⟨h.clean text lo (by omega) ok.1,e.reject (P:=P) (by omega) ?_,
    e.virtual (P:=P) (by omega) ok.2.2⟩
  exact fun i nx far => Int.lt_of_le_of_lt margin (ok.2.1 i nx far)

theorem key (lo : a≤i) (hi : i+20*s.g≤b)
    (key : rawKey R (letters t) s (K.coord w i)) : rawKey R w s i := by
  rintro ⟨q,pos,sml,agree⟩
  refine key ⟨q,pos,sml,?_⟩
  have span := h.review text lo hi
  intro j l r
  dsimp only
  let k := i+(j-K.coord w i)
  have hk : k+K.coord w i=i+j := by unfold k;omega
  rw [←span.same k j (by omega) (by omega) (by omega),
      ←span.same (k+q:Nat) (j+q:Nat) (by omega) (by omega) (by omega)]
  exact agree k (by omega) (by omega)

end Corridor
end
end GSH.Mixed.Geom
