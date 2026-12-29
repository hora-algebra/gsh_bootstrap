module

public import GSH.Mixed.MirrorDue

@[expose] public section

/-! Slicing a pulse after an arbitrary prefix, and literal
cancellation at a canonical boundary. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider
open scoped Classical
noncomputable section
variable {α M V D I : Type} {d q : Nat} {a : α}
    {Q : Inquiry (Symbol α M D d) I V} {read : Q.Reader} {T : Action α M V}
    {b : V} {t t' x x' y y' u v e : Tape α M D d}

theorem Pulse.tail (h : Pulse Q T t (x++y) b) (ne : y≠[]) :
    Pulse Q T (t++x) y b := by
  obtain ⟨z,c,rfl⟩ := Journal.finish_end ne
  rcases h with ⟨eq,_⟩|⟨l,d,v,eq,early,price⟩
  · simp at eq
  rw [←List.append_assoc] at eq
  have len := congrArg List.length eq
  simp only [List.length_append,List.length_singleton] at len
  obtain ⟨m,_⟩ := List.append_inj eq (by rw [List.length_append];omega)
  refine Or.inr ⟨_,_,_,rfl,?_,by rw [List.append_assoc];exact price⟩
  intro a t₀ f _
  rw [List.append_assoc]
  exact early (x++a) t₀ (by rw [←m,f,List.append_assoc]) (by simp_all)

theorem Canonical.peel (h : Canonical (x++y)) : Canonical y := by
  rw [←Canonical.counted,head_advance,List.length_append] at h
  by_cases z : headAt y=0
  · rw [z,Nat.add_zero,index_first (Nat.le_refl _)] at h
    have k := index_le x (headAt x)
    exact Or.inl (List.eq_nil_of_length_eq_zero (by omega))
  rw [index_later (by omega),Nat.add_sub_cancel_left] at h
  exact Canonical.counted.mp (by omega)

theorem Canonical.before (h : Canonical x) (le : headAt x≤headAt t)
    (eq : t++y=x++u) : ∃ v, t=x++v ∧ u=v++y := by
  rcases List.append_eq_append_iff.mp eq with ⟨v,rfl,rfl⟩|exist
  · have a := Canonical.counted.mpr h
    rw [head_advance] at le
    rw [head_advance,index_first le,List.length_append] at a
    have e := index_le t (headAt t+headAt v)
    have z : v=[] := List.eq_nil_of_length_eq_zero (by omega)
    subst v
    simp
  exact exist

theorem split_prior (lt : headAt t<headAt x) (eq : t++y=x++u) :
    ∃ v, x=t++v ∧ y=v++u := by
  rcases List.append_eq_append_iff.mp eq with exist|⟨v,rfl,_⟩
  · exact exist
  rw [head_advance] at lt;omega

end
end GSH.Mixed.Cold
