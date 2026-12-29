module

public import GSH.Mixed.Geom.Smooth

@[expose] public section

/-! Every earlier active output and its entire saved frame
are ordered identically under the unilateral construction. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom.Tape
open GSH.Avoider GSH.High
open scoped Classical
noncomputable section

variable {α M V D : Type} {L d : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {t u v w : Tape α M D g.d}
  {x b c z i j h : Nat} {a : α}

variable {t₀ u₀ p r : Tape α M D d} {k : Kind} {trim : Fin (3*d+1)} {z₀ : D}

theorem Smooth.earlier (prf : Smooth a t₀ u₀ x)
    (eq : t₀=p ++ .output trim k z₀::r) (active : k≠.passive) (early : headAt p<x) :
    ∃ r', u₀=p ++ .output trim k z₀::r' := by
  obtain ⟨l,v,w,rfl,rfl,q,_,_⟩ := prf
  rcases List.append_eq_append_iff.mp eq with ⟨t,e,s⟩|⟨t,e,s⟩
  · have out : Finished v (width t) k trim z₀ r := ⟨t,s,rfl⟩
    have := (q.exits out).2 active
    rw [e,headAt,letters_append,List.length_append] at early
    unfold width headAt at this
    omega
  cases t with
  | nil =>
    rw [List.append_nil] at e
    have out : Finished v 0 k trim z₀ r := ⟨[],s.symm,rfl⟩
    have := (q.exits out).2 active
    rw [e] at this
    omega
  | cons σ t =>
    rw [List.cons_append] at s
    have eq := (List.cons.inj s).1
    subst σ
    exact ⟨t++w,by rw [e,List.append_assoc,List.cons_append]⟩

end
end GSH.Mixed.Geom.Tape
