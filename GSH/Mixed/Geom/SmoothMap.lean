module

public import GSH.Mixed.Geom.Smooth

@[expose] public section

/-! Varying the saved alphabet, for example erasing the
parallel hard assignment track. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom.Tape
open GSH.Avoider GSH.High
open scoped Classical
noncomputable section

variable {α M V D : Type} {L d : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {t u v w : Tape α M D g.d}
  {x b c z i j h : Nat} {a : α}

variable {D' : Type} {f : D → D'} {t₀ u₀ : Tape α M D d} {r : Tape α M D' d}
    {k : Kind} {trim : Fin (3*d+1)} {z₀ : D'} {b₀ : Int}

theorem finished_of_map (fin : Finished (mapPayload f t₀) b₀ k trim z₀ r) :
    ∃ y v, Finished t₀ b₀ k trim y v ∧ f y=z₀ ∧ mapPayload f v=r := by
  obtain ⟨p,e,eq⟩ := fin
  unfold mapPayload at e
  obtain ⟨l,w,rfl,head,rest⟩ := List.map_eq_append_iff.mp e
  obtain ⟨σ,u,rfl,endAt,tail⟩ := List.map_eq_cons_iff.mp rest
  cases σ with
  | output j k' y =>
    obtain ⟨rfl,rfl,rfl⟩ := Symbol.output.inj endAt
    refine ⟨y,u,⟨l,rfl,?_⟩,rfl,tail⟩
    rw [←head] at eq
    exact (width_map f l).symm.trans eq
  | _ => contradiction

theorem touches_map (f : D → D') (t₀ : Tape α M D d) (i : Nat) :
    Touches (mapPayload f t₀) i ↔ Touches t₀ i := by
  induction t₀ generalizing i with
  | nil => exact Iff.rfl
  | cons σ t ih =>
    cases σ <;> cases i <;> simp only [mapPayload,List.map_cons,Symbol.mapPayload,Touches] at * <;>
      simp only [ih]

theorem Calm.map (q : Calm d h x t₀) (f : D → D') :
    Calm d h x (mapPayload f t₀) := by
  refine ⟨by simpa only [headAt,mapPayload_letters] using q.length,
    fun i lo touch => q.clear _ lo ((touches_map f _ _).mp touch),?_⟩
  intro _ _ _ _ _ fin
  obtain ⟨_,_,out,_⟩ := finished_of_map fin
  exact q.exits out

theorem Smooth.map (prf : Smooth a t₀ u₀ x) (f : D → D') :
    Smooth a (mapPayload f t₀) (mapPayload f u₀) x := by
  obtain ⟨l,v,w,rfl,rfl,p,q,same⟩ := prf
  refine ⟨_,_,_,mapPayload_append f l v,mapPayload_append f l w,?_,?_,?_⟩
  · simpa only [headAt,mapPayload_letters] using p.map f
  · simpa only [headAt,mapPayload_letters] using q.map f
  simpa only [headAt,mapPayload_letters] using same

end
end GSH.Mixed.Geom.Tape
