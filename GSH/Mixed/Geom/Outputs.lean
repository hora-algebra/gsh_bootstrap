module

public import GSH.Mixed.Geom.Syntax

@[expose] public section

/-! Exact output occurrences remember the ordered suffix,
including when two delimiters share a letter coordinate. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.High GSH.Avoider
variable {α M D D' : Type} {d L : Nat}
  {t u v r : Tape α M D d} {x : Int} {k : Kind} {j : Fin (3*d+1)} {y : D}

namespace Tape
def width (t : Tape α M D d) : Int := (letters t).length

theorem nonneg (t : Tape α M D d) : 0 ≤ width t := Int.natCast_nonneg _

@[simp] theorem width_append (u v : Tape α M D d) :
    width (u++v) = width u + width v := by
  simp [width]

@[simp] theorem width_plain (w : Word α) :
    width (plain w : Tape α M D d) = w.length := by simp [width]

@[simp] theorem width_empty : width ([] : Tape α M D d) = 0 := rfl

@[simp] theorem width_output (r : Tape α M D d) :
    width (.output j k y :: r) = width r := rfl

@[simp] theorem width_letter (a : α) (r : Tape α M D d) :
    width (.letter a :: r) = width r + 1 := by simp [width,letters,Symbol.literal]

@[simp] theorem width_map (f : D → D') (u : Tape α M D d) :
    width (mapPayload f u) = width u := by simp [width]

def Finished (t : Tape α M D d) (x : Int) (k : Kind) (j : Fin (3*d+1)) (y : D)
    (r : Tape α M D d) : Prop :=
  ∃ u, t=u ++ .output j k y :: r ∧ width u=x

namespace Finished

theorem width_eq (h : Finished t x k j y r) : width t = x + width r := by
  obtain ⟨u,rfl,rfl⟩ := h
  rw [width_append,width_output]

theorem bounds (h : Finished t x k j y r) : 0≤x ∧ x≤width t := by
  obtain ⟨u,rfl,rfl⟩ := h
  rw [width_append,width_output]
  exact ⟨nonneg _,Int.le_add_of_nonneg_right (nonneg _)⟩

theorem append (h : Finished t x k j y r) (v : Tape α M D d) :
    Finished (t++v) x k j y (r++v) := by
  obtain ⟨u,rfl,rfl⟩ := h
  exact ⟨u,by rw [List.append_assoc,List.cons_append],rfl⟩

theorem prepend (h : Finished t x k j y r) (v : Tape α M D d) :
    Finished (v++t) (width v+x) k j y r := by
  obtain ⟨u,rfl,rfl⟩ := h
  exact ⟨v++u,(List.append_assoc ..).symm,width_append _ _⟩

theorem split (h : Finished (u++v) x k j y r) :
    (∃ s, Finished u x k j y s ∧ r=s++v) ∨ Finished v (x-width u) k j y r := by
  obtain ⟨z,e,rfl⟩ := h
  rcases List.append_eq_append_iff.mp e with ⟨a,ha,hv⟩|⟨b,hb,e⟩
  · right
    exact ⟨a,hv,by rw [ha,width_append]; omega⟩
  · cases b with
    | nil =>
      right
      refine ⟨[],?_,?_⟩
      · simpa using e.symm
      · simp [hb]
    | cons s b =>
      rw [List.cons_append,List.cons.injEq] at e
      obtain ⟨rfl,h⟩ := e
      exact Or.inl ⟨b,⟨z,hb,rfl⟩,h⟩

theorem map (h : Finished t x k j y r) (f : D → D') :
    Finished (mapPayload f t) x k j (f y) (mapPayload f r) := by
  obtain ⟨u,rfl,rfl⟩ := h
  refine ⟨mapPayload f u,?_,width_map _ _⟩
  rw [mapPayload_append]
  rfl

theorem unique (a : Finished t x k j y r) (b : Finished t x k j y v)
    (s : r.length=v.length) : r=v := by
  obtain ⟨u,rfl,_⟩ := a
  obtain ⟨z,e,_⟩ := b
  exact (List.cons.inj (List.append_inj_right' e (by simp [s]))).2

end Finished

def NoExit (t : Tape α M D d) : Prop :=
  ∀ ⦃x k j y r⦄, ¬Finished t x k j y r

namespace NoExit

theorem nil : NoExit ([] : Tape α M D d) := by
  rintro x k j y r ⟨u,h,_⟩
  simp at h

theorem single {s : Symbol α M D d} (o : s.closed=false) : NoExit [s] := by
  rintro x k j y r ⟨u,h,_⟩
  rcases List.singleton_eq_append_iff.mp h with ⟨_,e⟩|⟨_,e⟩
  · have eq := (List.cons.inj e).1
    subst s
    contradiction
  · contradiction

theorem append (a : NoExit u) (b : NoExit v) : NoExit (u++v) := by
  intro x k j y r h
  rcases h.split with ⟨_,t,_⟩|t
  · exact a t
  · exact b t

theorem plain (w : Word α) : NoExit (Tape.plain w : Tape α M D d) := by
  induction w with
  | nil => exact nil
  | cons c w ih => exact append (u:=[.letter c]) (single rfl) ih

theorem place (m : Option M) : NoExit (Frame.place m : Tape α M D d) := by
  cases m with
  | none => exact nil
  | some m => exact single (s:=.stamp m) rfl

theorem before (f : Frame α M D d) : NoExit f.before := by
  unfold Frame.before
  refine append (append (single rfl) ?_) (place _)
  split
  · exact single rfl
  · exact nil

theorem interior (f : Frame α M D d) : NoExit f.interior :=
  append (append (before f) (plain _)) (place _)

end NoExit

end Tape
end GSH.Mixed.Geom
