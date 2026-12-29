module

public import GSH.Mixed.Geom.Review
public import GSH.Mixed.Geom.SignedQuiet

@[expose] public section

/-! The actual western and eastern tests at a marker are
portable over short literal windows. Extrapolation on the
eastern side uses the right window alone. -/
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

namespace Review
variable (u : Review R w w' a b n)
include u

theorem reject (space : 2*g.d≤n)
    (ok : P.lamp.reject g.d 0 (line R.letter w) a) :
    P.lamp.reject g.d 0 (line R.letter w') b := by
  intro t next quick
  have good : Same b (b+(n:Int)) (shift (line R.letter w) ((a:Int)-b)) (line R.letter w') :=
    fun i l r => u.same ((a:Int)-b+i) i (by omega) (by omega) (by omega)
  have seen := GSH.Mix.Terminal.actual_next P.lamp.future next good
    (by have := P.lamp.look;have := P.period;have := P.lamp.bp;have := K.small;omega)
  have old := P.lamp.after seen (v:=(a:Int)) (by omega)
  have result := ok _ old (by omega)
  rwa [show (a:Int)-b+t-a=t-b by omega] at result

theorem virtual (space : 5*g.d≤n)
    (ok : P.lamp.virtualPast g.d (line R.letter w) a) :
    P.lamp.virtualPast g.d (line R.letter w') b := by
  rintro ⟨f,q,t,word,before,after,mark⟩
  apply ok
  refine ⟨shift f ((b:Int)-a),q,(a:Int)-b+t,⟨shifted_least word.least _,word.size,?_⟩,
    by omega,by omega,?_⟩
  · intro i l r
    exact (u.same _ ((b:Int)-a+i) l (by omega) (by omega)).trans
      (word.agrees _ (by omega) (by omega))
  rw [P.lamp.west,show (b:Int)-a+(a-b+t)=t by omega]
  exact mark

theorem empty (space : 40*K.C*g.d≤n) (ok : NoPrefix K w a) : NoPrefix K w' b := by
  intro q f small least _ same
  have := Nat.mul_le_mul_left (40*K.C) small
  have := u.earlier
  apply ok q (shift f ((b:Int)-a)) small (shifted_least least _) (by omega)
  intro i l r
  exact (u.same _ ((b:Int)-a+i) l (by omega) (by omega)).trans
    (same _ (by omega) (by omega))

variable (wide : 1502*g.base*g.d≤n)
include wide

theorem nextShape (ok : NextShape P w a) : NextShape P w' b := by
  cases ok with
  | ordinary no =>
    have := K.margins
    have := Nat.mul_le_mul_right g.d (show 40*K.C≤1502*g.base by omega)
    exact .ordinary (u.empty (by omega) no)
  | @extra F yes lo hi early ok =>
    have := Nat.mul_le_mul_left (1502*g.base) yes.small
    obtain ⟨G,pair,good,start⟩ := u.rim yes lo (by omega) (by omega)
    have := pair.right
    exact .extra good start (by omega) (by rw [←pair.period];omega) (pair.legal yes ok)

theorem right (ok : RightTest P w a) : RightTest P w' b := by
  have := K.margins
  have := g.positive
  have := Nat.le_mul_of_pos_right (1502*g.base) g.positive
  exact ⟨u.nextShape wide ok.shape,u.reject (by omega) ok.reject,u.virtual (by omega) ok.virtual⟩

theorem quiet (ok : RightTest P w a) (signed : SignedRight K w a) :
    SignedRight K w' b := by
  intro G yes lo hi
  have := K.margins
  have := Nat.le_mul_of_pos_right (40*K.C) yes.positive
  have early : G.hi<b+n := by
    cases u.nextShape wide ok.shape with
    | ordinary no =>
      have := no.excludes yes lo
      omega
    | @extra H lit start endAt early _ =>
      have e := lit.unique yes (by omega)
      subst H
      have := Nat.mul_le_mul_left (1502*g.base) yes.small
      omega
  obtain ⟨F,pair,good,start⟩ := u.symm.rim yes lo (by omega) early
  have := pair.right
  have more : a+40*K.C*F.q≤F.hi := by rw [←pair.period];omega
  have whole : F.Yes R w (2*K.pre) := Run.support_size good.support (by omega)
  have eq := pair.age P.covariant yes (by have := yes.offset;have := yes.small;omega)
    good (by have := good.offset;have := good.small;omega)
  unfold SignedQuiet
  rw [eq]
  exact signed F whole start more

end Review
end
end GSH.Mixed.Geom
