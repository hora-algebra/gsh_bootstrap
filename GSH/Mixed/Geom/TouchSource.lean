module

public import GSH.Mixed.Geom.FrameTouches
public import GSH.Mixed.Geom.Canonical

@[expose] public section

/-! Every mark on an actual tape comes from an ordered panel.
Rule 2 uses only a valid active output; all other marks are explicit. -/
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
variable {l r q : List (Run α)} {n : Nat} {y : Run α → Prior → D}

theorem Control.mark_source (touch : Touches (K.interval w T y p q n) x) :
    ∃ l F r i, q=l++F::r ∧
      x=headAt (K.before w T y p l F)+i ∧
      let a := K.next w p l
      (F.frame K w a T (y F a)).Touched i := by
  induction q generalizing p x with
  | nil =>
    rw [interval,stream,List.nil_append] at touch
    exact (touches_plain _ _ touch).elim
  | cons F q ih =>
    rw [interval_cons] at touch
    rcases (touches_append _ _ _).mp touch with here|⟨j,e,h⟩
    · rw [step] at here
      rcases (touches_append _ _ _).mp here with off|⟨i,f,u⟩
      · exact (touches_plain _ _ off).elim
      exact ⟨[],F,q,i,rfl,by
        dsimp only [before,interval,stream,next,List.nil_append]
        exact f.symm,((F.frame K w p T (y F p)).mark_emit _).mp u⟩
    · obtain ⟨l,X,r,i,rfl,whereAt,v⟩ := ih h
      refine ⟨F::l,X,r,i,rfl,?_,v⟩
      dsimp only [before,next]
      rw [interval_cons,head_append]
      unfold before at whereAt
      omega

namespace Panel
variable {B : Panel K w T t}

def Explicit (B : Panel K w T t) (x : Nat) : Prop :=
  (x=B.start ∧ (B.frame.extra ∨ B.frame.initial≠none)) ∨ (x=B.stop ∧ B.frame.terminal≠none)

theorem explicit_iff (B : Panel K w T t) (x : Nat) :
    B.Explicit x ↔ ∃ i, x=B.start+i ∧ B.frame.Touched i := by
  constructor
  · rintro (⟨rfl,h⟩|⟨rfl,h⟩)
    · exact ⟨0,rfl,Or.inl ⟨rfl,h⟩⟩
    · exact ⟨_,rfl,Or.inr ⟨rfl,h⟩⟩
  · rintro ⟨i,rfl,(⟨rfl,h⟩|⟨rfl,h⟩)⟩
    · exact Or.inl ⟨rfl,h⟩
    · exact Or.inr ⟨rfl,h⟩

theorem Explicit.touches (h : B.Explicit x) : Touches t x := by
  obtain ⟨i,rfl,h'⟩ := (B.explicit_iff _).mp h
  exact touch_frame (f:=B.frame) B.text h'

theorem touches (text : t=K.project w T y) (touch : Touches t x) :
    ∃ B : Panel K w T t, B.Actual y ∧ B.Explicit x := by
  rw [text] at touch
  obtain ⟨l,F,r,i,s,e,h⟩ := Control.mark_source touch
  obtain ⟨B,k,rfl⟩ := at_list text s
  refine ⟨B,⟨l,r,k⟩,(B.explicit_iff _).mpr ⟨i,by rw [start,k.preceding];exact e,?_⟩⟩
  rw [frame,k.recorded,k.fromPrior]
  exact h

theorem marks (text : t=K.project w T y) (live : x<headAt t)
    (mark : (observed T R t x).2≠none) :
    ∃ B : Panel K w T t, B.Actual y ∧
      (B.Explicit x ∨ x=B.stop ∧ B.frame.kind≠.passive ∧ bridge T R.letter t x) := by
  by_cases off : Touches t x
  · obtain ⟨B,h,k⟩ := touches text off
    exact ⟨B,h,Or.inl k⟩
  have new : bridge T R.letter t x := Classical.byContradiction fun no =>
    mark ((signal_clear _ _ _ _).mpr ⟨live,off,no⟩)
  obtain ⟨k,j,y',r,h,e⟩ := new.1
  obtain ⟨B,h',s,rfl,_⟩ := at_out text h
  exact ⟨B,h',Or.inr ⟨by omega,e,new⟩⟩

end Panel
end
end GSH.Mixed.Geom
