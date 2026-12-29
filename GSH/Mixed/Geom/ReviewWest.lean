module

public import GSH.Mixed.Geom.ReviewHigh

@[expose] public section

/-! An ordinary key, or the long count of a shifted left,
is already present on the unilateral letter interval. -/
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

structure Stem (F G : Run α) : Prop where
  start : G.lo=F.lo
  period : G.q=F.q
  phase : G.f=F.f

namespace Stem
variable (pair : Stem F G)
include pair

theorem starts (R : Raw α g) : G.start R=F.start R := by
  rw [Run.start,pair.start,pair.period,pair.phase]
  rfl

theorem pos (R : Raw α g) (i : Nat) : G.pos R i=F.pos R i := by
  unfold Run.pos
  rw [pair.starts,pair.period]

theorem age (R : Raw α g) (a : Nat) : G.leftAge R a=F.leftAge R a := by
  unfold Run.leftAge
  rw [pair.starts,pair.period]

theorem legal (ok : P.Legal F a) : P.Legal G a := by
  unfold Pins.Legal
  rw [pair.period,pair.phase]
  exact ok

end Stem

def LitLeft (P : Pins K) (w : Word α) (a : Nat) :=
  P.lamp.clean (line R.letter w) a ∧
    ((∃ (s : GSH.Sites.Scale) (i : Nat), s.g=g.d+1 ∧ rawKey R w s i ∧
        a+2*g.d≤i+2*K.pre ∧ i+20*s.g+30*g.d≤a) ∨
     (∃ F : Run α, Shifted P w a F ∧ F.lo+2*K.pre+2*g.d≤a))

namespace Fragment
variable (u : Fragment R w w' 0 a)
include u

theorem key (ok : rawKey R w s i) (seen : i+20*s.g≤a) :
    rawKey R w' s i := by
  rintro ⟨q,pos,small,cycle⟩
  refine ok ⟨q,pos,small,?_⟩
  intro j lo hi
  dsimp only
  rw [u.agree _ (by omega) (by omega),u.agree _ (by omega) (by omega)]
  exact cycle _ lo hi

theorem stem (ok : F.Yes R w L) (reached : a≤F.hi)
    (seen : F.lo+e+2*g.d≤a) :
    ∃ G, Stem F G ∧ G.Yes R w' e ∧ a≤G.hi := by
  obtain ⟨G,l,q,f,h,support⟩ := u.forward ok (.inl rfl) (by omega)
  exact ⟨G,⟨l,q,f⟩,Run.support_size support (by omega),by omega⟩

theorem shifted (ok : Shifted P w a F) (seen : F.lo+2*K.pre+2*g.d≤a) :
    ∃ G, Stem F G ∧ Shifted P w' a G := by
  obtain ⟨G,pair,yes,live⟩ := u.stem ok.support ok.live seen
  exact ⟨G,pair,yes,by rw [pair.starts];exact ok.past,live,by rw [pair.pos];exact ok.early,
    pair.legal ok.legal⟩

theorem clean (ok : P.lamp.clean (line R.letter w) a) (seen : g.d≤a) :
    P.lamp.clean (line R.letter w') a := by
  have := P.period
  have := P.lamp.look
  have := P.lamp.bp
  have := K.small
  exact P.lamp.pastValid u.symm.agree (by omega) ok

theorem tested (ok : LitLeft P w a) : LeftTest P w' a := by
  have := K.wide
  rcases ok with ⟨clean,⟨s,i,align,key,lo,hi⟩|⟨F,shifted,seen⟩⟩
  · exact ⟨.ordinary align (u.key key (by omega)) lo hi,u.clean clean (by omega)⟩
  obtain ⟨G,_,good⟩ := u.shifted shifted seen
  exact ⟨.shifted good,u.clean clean (by omega)⟩

end Fragment
end
end GSH.Mixed.Geom
