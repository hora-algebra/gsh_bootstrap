module

public import GSH.Mixed.Geom.Straddle

@[expose] public section

/-! A literal continuation with unmarked seam identifies one
actual source. Membership in a common low tag is not assumed. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

open Tape
variable {l r : List (Run α)} {y : Run α → Prior → D}
  {U : Panel K w T t} {a b c n n₂ : Nat} {B : Group α} {P : Pins K}

namespace HighMeeting
variable (h : HighMeeting K w n a b n₂)
    (text : t=K.project w T y) (shifted : Shifted P w a F)
    (west : P.lamp.clean (line R.letter w) a) (right : RightTest P w b)
    (room : n+5*g.d≤a)
include h text shifted right room

theorem across (far : K.coord w b+7*g.d≤K.coord w n₂)
    (future : ∀ j : Nat, j<3*g.d →
        line R.letter w ((b:Int)+j)=F.f ((a:Int)+j))
    (no : ∀ i : Nat, i≤K.coord w b → K.coord w b≤i+seamMargin K →
        (observed T R t i).2=none) :
    Across T R t (K.coord w b) F.q (atGap F a (K.coord w b)) := by
  let c := K.coord w b
  have west := h.view text
  obtain ⟨l,r,z,u,v,_,_,_,cut⟩ := h.seam T y
  have := shifted.past
  have := shifted.support.offset
  have := shifted.live
  have size := h.straight.fix n₂ (by have := h.long;omega) (Nat.le_refl _)
  refine ⟨shifted_least shifted.support.support.primitive _,shifted.support.small,?_⟩
  intro i left last
  have lit : (observed T R t i).2=none := by
    by_cases bound : i≤K.coord w b ∧ K.coord w b≤i+seamMargin K
    · exact no _ bound.1 bound.2
    rw [h.unchanged (.shifted shifted) right text (by omega) (by omega) (by omega)]
  apply Prod.ext _ lit
  rw [observed,signal_label]
  by_cases early : i<K.coord w b
  · let x := i+a-K.coord w b
    have range : n≤x ∧ x<a ∧ i+a=K.coord w b+x ∧ F.lo≤x := by unfold x;omega
    rw [west x i range.1 range.2.1 range.2.2.1,shifted.support.support.letters _
      (by omega) (by omega)]
    unfold atGap shift
    congr 1
    omega
  let x := b+(i-K.coord w b)
  have range : b≤x ∧ x<n₂ := by unfold x;omega
  have atX := h.straight.fix x range.1 (Nat.le_of_lt range.2)
  have place : i=K.coord w x := by unfold x at *;omega
  have e := h.straight.read text range.1 range.2
  have fx : line R.letter w x=F.f ((a:Int)+(i-K.coord w b:Nat)) := by
    rw [show x=b+(i-K.coord w b) from rfl,Int.natCast_add]
    exact future _ (by omega)
  conv => lhs; rw [place,e.2,fx]
  unfold atGap shift
  congr 1
  omega

include west

theorem actual (clean : Across T R t (K.coord w b) F.q (atGap F a (K.coord w b))) :
    ∃ U : Panel K w T t, U.Actual y ∧ U.run=F ∧ Straddle U a b ∧
      (K.Q₀<F.q → a=b ∧ U.erased=0) := by
  rcases high_join h.phase (by have := h.long;have := h.live;omega)
    h.ordered h.pads h.left h.right with e|⟨l,r,B,q,z⟩
  · subst b
    obtain ⟨U,k,e⟩ := Panel.at_run text shifted.support
    have cross := h.unpadded shifted k e room
    have pos := U.ok.run.positive
    have size := Nat.le_mul_of_pos_right U.erased pos
    have := cross.length
    exact ⟨U,k,e,cross,fun _ => ⟨rfl,by omega⟩⟩
  obtain ⟨d,m,guard,short,inner⟩ := h.coverR
  have safe := z.protect guard short (by have := h.long;omega) (Nat.le_refl b)
  obtain ⟨e,small,rfl⟩ := z.single text shifted west right safe clean
  obtain ⟨U,k,same,trace⟩ := z.head text (.shifted shifted) right safe
  have final : B.last R=b := z.last
  rw [←final] at trace
  exact ⟨U,k,same.trans e,by rw [←z.first,←final];exact trace.straddle same,
    fun large => (Nat.not_le_of_gt large small).elim⟩

end HighMeeting
end
end GSH.Mixed.Geom
