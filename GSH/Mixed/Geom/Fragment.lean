module

public import GSH.Mixed.Geom.Saturate

@[expose] public section

/-! Exact dependence on a raw interval.  The endpoints at
which a letter is needed are explicit in the hypotheses. -/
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

variable {G H : Run α} {d k h : Nat} {w' w'' : Word α} {y' : Run α → Prior → D}

structure Fragment (R : Raw α g) (w w' : Word α) (a b : Nat) : Prop where
  left : b≤w.length
  right : b≤w'.length
  agree : Same a b (line R.letter w) (line R.letter w')

namespace Fragment
variable (u : Fragment R w w' a b)
include u

theorem symm : Fragment R w' w a b :=
  ⟨u.right,u.left,fun i lo hi => (u.agree i lo hi).symm⟩

theorem smaller (start : a≤c) (stop : h≤b) : Fragment R w w' c h :=
  ⟨Nat.le_trans stop u.left,Nat.le_trans stop u.right,fun i lo hi => u.agree i (by omega) (by omega)⟩

theorem then_same (v : Fragment R w' w'' a b) : Fragment R w w'' a b :=
  ⟨u.left,v.right,fun i lo hi => (u.agree i lo hi).trans (v.agree i lo hi)⟩

theorem yes (source : F.Yes R w L) (lo : a=0 ∨ a<F.lo) (hi : F.hi<b) :
    F.Yes R w' L := by
  have := u.right
  have := u.left
  have := source.support.left
  refine ⟨⟨source.support.left,by omega,source.small,source.support.primitive,?_,?_,?_⟩,source.2⟩
  · intro i below above
    rw [←u.agree i (by omega) (by omega),source.support.letters i below above]
  · intro pos
    rw [←u.agree _ (by omega) (by omega)]
    exact source.support.begins pos
  · intro _
    rw [←u.agree _ (by omega) (by omega)]
    exact source.support.ends (by omega)

theorem exact (lo : a=0 ∨ a<F.lo) (hi : F.hi<b) :
    F.Yes R w L ↔ F.Yes R w' L :=
  ⟨fun h => u.yes h lo hi,fun h => u.symm.yes h lo hi⟩

theorem forward (source : F.Yes R w L) (lo : a=0 ∨ a<F.lo)
    (extent : F.lo≤b) :
    ∃ G : Run α, G.lo=F.lo ∧ G.q=F.q ∧ G.f=F.f ∧ min F.hi b≤G.hi ∧
      R.Support w' G.lo G.hi G.q G.f := by
  by_cases hi : F.hi<b
  · exact ⟨F,rfl,rfl,rfl,Nat.min_le_left _ _,(u.yes source lo hi).support⟩
  have literal : Same F.lo b (line R.letter w') F.f := by
    intro i low high
    rw [←u.agree i (by omega) high,source.support.letters i low (by omega)]
  obtain ⟨d,pass,bound,full,final⟩ := Run.extend_right literal u.right
  refine ⟨⟨F.lo,d,F.q,F.f⟩,rfl,rfl,rfl,Nat.le_trans (Nat.min_le_right _ _) pass,
    ⟨by dsimp only;omega,bound,source.small,source.support.primitive,full,?_,final⟩⟩
  change 0<F.lo → _
  intro pos
  dsimp only
  rw [←u.agree _ (by omega) (by omega)]
  exact source.support.begins pos

end Fragment
end
end GSH.Mixed.Geom
