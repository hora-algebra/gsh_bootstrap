module

public import GSH.Mixed.Geom.SmoothTrans
public import GSH.Mixed.Geom.SmoothEnd

@[expose] public section

/-! Exact synchronization through every prior hard stop.
Only the current episode can have an unresolved final header. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom.Tape
open GSH.Avoider GSH.High
open scoped Classical
noncomputable section

variable {α M V D : Type} {L d : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {t u v w : Tape α M D g.d}
  {x b c z i j h : Nat} {a : α}

open GSH.Mixed.Cold
variable {l p t₀ u₀ : Tape α M D d}

theorem Through.earlier {t u : Tape α M D d} (s : Through t)
    (agree : Smooth a (t++l) u x) (early : headAt t<x) :
    ∃ r, u=t++r := by
  obtain ⟨z,j,k,y,rfl,_,live⟩ := s
  have pre : headAt z<x := by
    rw [head_advance] at early
    omega
  have e : z++[Symbol.output j k y]++l=z ++ .output j k y::l := by
    rw [List.append_assoc];rfl
  obtain ⟨r,eq⟩ := agree.earlier e (Kind.active live) pre
  exact ⟨r,by rw [List.append_assoc];exact eq⟩

namespace Smooth
variable (agree : Smooth a t₀ u₀ x)
include agree

theorem first (prior : headAt (cutSeal t₀).1<x) :
    Through (cutSeal t₀).1 ∧ (cutSeal t₀).1=(cutSeal u₀).1 ∧
      Smooth a (cutSeal t₀).2 (cutSeal u₀).2 (x-headAt (cutSeal t₀).1) := by
  have hard : Through (cutSeal t₀).1 := by
    rcases through_or_clear t₀ with e|e
    · exact e
    rw [noSeal e] at prior
    exact (Nat.not_lt.mpr agree.lengths.1 prior).elim
  have step : Smooth a ((cutSeal t₀).1++(cutSeal t₀).2) u₀ x := by
    rw [combined];exact agree
  obtain ⟨r,eq⟩ := hard.earlier step prior
  rw [eq] at step ⊢
  rw [hard.split]
  exact ⟨hard,rfl,step.strip⟩

theorem within (live : x≤headAt (cutSeal t₀).1) : x≤headAt (cutSeal u₀).1 := by
  apply Nat.le_of_not_gt
  intro early
  have eq := (agree.symm.first early).2.1
  rw [eq] at early
  omega

theorem episode (live : x≤headAt (cutSeal t₀).1) :
    Smooth a (cutSeal t₀).1 (cutSeal u₀).1 x :=
  (agree.head (combined _).symm live).head₂ (combined _).symm (agree.within live)

theorem segments :
    (Through (cutSeal t₀).1 ∧ (cutSeal t₀).1=(cutSeal u₀).1 ∧
      headAt (cutSeal t₀).1<x ∧
      Smooth a (cutSeal t₀).2 (cutSeal u₀).2 (x-headAt (cutSeal t₀).1)) ∨
      Smooth a (cutSeal t₀).1 (cutSeal u₀).1 x := by
  by_cases early : headAt (cutSeal t₀).1<x
  · obtain ⟨h,e,q⟩ := agree.first early
    exact .inl ⟨h,e,early,q⟩
  exact .inr (agree.episode (by omega))

end Smooth
end
end GSH.Mixed.Geom.Tape
