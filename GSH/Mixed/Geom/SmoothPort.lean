module

public import GSH.Mixed.Geom.SmoothBase

@[expose] public section

/-! A right trim queries at most three full periods of
the following text. Late passive outputs are harmless. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom.Tape
open GSH.Avoider GSH.High
open scoped Classical
noncomputable section

variable {α M V D : Type} {L d : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {t u v w : Tape α M D g.d}
  {x b c z i j h : Nat} {a : α}


theorem delay_origin (u : Tape α M D d) :
    NoExit u ∨ ∃ k j y r, Finished u (delay u) k j y r := by
  induction u with
  | nil => exact Or.inl .nil
  | cons a u ih =>
    by_cases closed : a.closed=true
    · cases a with
      | output j k y => exact Or.inr ⟨k,j,y,u,[],rfl,rfl⟩
      | _ => contradiction
    rcases ih with no|⟨k,j,y,r,f⟩
    · left
      intro _ _ _ _ _ fin
      change Finished ([a]++u) _ _ _ _ _ at fin
      rcases fin.split with ⟨_,e,_⟩|e
      · exact NoExit.single (Bool.eq_false_iff.mpr closed) e
      exact no e
    right
    refine ⟨k,j,y,r,?_⟩
    have e := f.prepend [a]
    have eq : width [a]+(delay u:Int)=delay (a::u) := by
      cases a <;> first | contradiction | simp [width,letters,List.filterMap_cons,Symbol.literal,delay] <;> omega
    rw [eq] at e
    exact e

theorem Calm.delay_low (q : Calm g.d h x u) : x≤h+delay u+4*g.d := by
  rcases delay_origin u with no|⟨_,_,_,_,f⟩
  · have := q.length
    have eq := delay_clear no []
    rw [List.append_nil] at eq
    unfold headAt at *
    omega
  have := (q.exits f).1
  omega

theorem delay_both (r v w : Tape α M D d) :
    delay (r++v)=delay (r++w) ∨
      (delay (r++v)=headAt r+delay v ∧ delay (r++w)=headAt r+delay w) := by
  rcases delay_origin r with no|⟨_,_,_,_,f⟩
  · exact Or.inr ⟨delay_clear no v,delay_clear no w⟩
  have := (f.append v).delay_bound
  have := (f.append w).delay_bound
  have := delay_append r v
  have := delay_append r w
  omega

namespace Smooth
variable (prf : Smooth a t u x)
include prf

theorem port (early : b+7*g.d<x) (P : Port t b) :
    ∃ Q : Port u b, P.x=Q.x ∧ P.k=Q.k ∧ P.j=Q.j ∧ P.place=Q.place ∧
      (P.forced ↔ Q.forced) := by
  obtain ⟨l,v,w,rfl,rfl,p,q,_⟩ := prf
  have := P.lower
  rcases P.read.split with ⟨r,h,e⟩|h
  · let Q : Port (l++w) b := ⟨P.x,P.k,P.j,P.data,r++w,h.append w,P.active,P.lower,P.upper⟩
    refine ⟨Q,rfl,rfl,rfl,?_,Iff.rfl⟩
    change P.x + min P.j.val (delay P.rest) = P.x + min P.j.val (delay (r++w))
    rw [e]
    rcases delay_both r v w with eq|⟨lo,hi⟩
    · rw [eq]
    have := h.width_eq
    have := P.j.isLt
    have := p.delay_low
    have := q.delay_low
    unfold width headAt at *
    omega
  have := (p.exits h).2 P.active
  unfold width headAt at *
  omega

end Smooth
end
end GSH.Mixed.Geom.Tape
