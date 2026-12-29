module

public import GSH.Mixed.Geom.Rim
public import GSH.Mixed.Geom.TrialLink

@[expose] public section

/-! A literal one-sided comparison, independent of any
phase or contact assertions. No extension beyond the
declared aperture is needed. -/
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

structure Review (R : Raw α g) (w w' : Word α) (a b n : Nat) : Prop where
  earlier : a+n≤w.length
  later : b+n≤w'.length
  same : ∀ (i j : Int), a≤i → i<a+(n:Int) → i+b=j+a →
    line R.letter w i=line R.letter w' j

namespace Review
variable (u : Review R w w' a b n)
include u

theorem symm : Review R w' w b a n :=
  ⟨u.later,u.earlier,fun i j l h e => (u.same j i (by omega) (by omega) (by omega)).symm⟩

theorem join (v : Review R w' w'' b c n) : Review R w w'' a c n := by
  refine ⟨u.earlier,v.later,?_⟩
  intro i j l h e
  exact (u.same i (i-a+b) l h (by omega)).trans (v.same _ j (by omega) (by omega) (by omega))

theorem shrink (small : e≤n) : Review R w w' a b e :=
  ⟨by have := u.earlier;omega,by have := u.later;omega,
    fun i j l h e => u.same i j l (by omega) e⟩

theorem guard (cov : OffsetCovariant R) (ok : Bare R w a (a+n) e) :
    Bare R w' b (b+n) e := by
  refine Bare.move cov ok u.earlier ?_
  intro i lo hi
  exact (u.same (a+i) (b+i) (by omega) (by omega) (by omega)).symm

theorem rim (yes : F.Yes R w L)
    (start : F.lo≤a) (inside : a≤F.hi) (endAt : F.hi<a+n) :
    ∃ G, Rim a b F G ∧ G.Yes R w' 0 ∧ G.lo≤b := by
  let hi := F.hi-a+b
  let f := shift F.f ((a:Int)-b)
  have later := u.later
  have eq : F.hi+b=hi+a := by unfold hi;omega
  have full : Same b hi (line R.letter w') f := by
    intro i l r
    change _=F.f ((a:Int)-b+i)
    rw [←u.same ((a:Int)-b+i) _ (by omega) (by omega) (by omega),
      yes.support.letters _ (by omega) (by omega)]
  obtain ⟨lo,before,actual,beginAt⟩ := Run.extend_left full
  let G : Run α := ⟨lo,hi,F.q,f⟩
  refine ⟨G,⟨eq,rfl,rfl⟩,⟨⟨?_,?_,yes.small,shifted_least yes.support.primitive _,
    actual,beginAt,?_⟩,Nat.zero_le _⟩,before⟩
  · change lo≤hi;omega
  · change hi≤w'.length;omega
  · change hi<w'.length → _
    intro near h
    apply yes.support.ends (by have := u.earlier;omega)
    rw [u.same _ (hi:Int) (by omega) (by omega) (by omega),h]
    exact congrArg F.f (show (a:Int)-b+hi=(F.hi:Int) by omega)

end Review

theorem Fragment.review (u : Fragment R w w' x z) (lo : x≤a) (hi : a+n≤z) :
    Review R w w' a a n := by
  refine ⟨Nat.le_trans hi u.left,Nat.le_trans hi u.right,?_⟩
  intro i j l h e
  rw [show j=i by omega]
  exact u.agree _ (by omega) (by omega)

theorem Slide.review (u : Slide R w w' a b) (hi : a+n≤w.length) :
    Review R w w' a b n :=
  ⟨hi,by have := u.extent;omega,fun _ _ l _ e => u.letter l e⟩

end
end GSH.Mixed.Geom
