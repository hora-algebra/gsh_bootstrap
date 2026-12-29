module

public import GSH.Mixed.Preimages

@[expose] public section

/-!
The historical cut is the first cut with the requested number
of letters. A tag lives on its last consumed letter, independently
of how many subsequent delimiter operations precede the query.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}


namespace Journal
variable {w t r : Journal α M D d} {x y z : Tape α M D d} {i j k m n : Nat}

def Paid (w : Journal α M D d) (i : Nat) :=
  ∃ k, i=k+1 ∧ (letters w)[k]?.map Prod.snd=some true

theorem Paid.bounds (h : Paid w i) : 0<i ∧ i≤headAt w := by
  obtain ⟨k,rfl,e⟩ := h
  have b : k<(letters w).length := by
    apply Nat.lt_of_not_ge
    intro k0
    rw [List.getElem?_eq_none k0] at e
    contradiction
  exact ⟨by omega,b⟩

theorem past (h : i≤headAt w) : Paid (w++t) i ↔ Paid w i := by
  simp only [Paid,letters_append]
  constructor <;> rintro ⟨k,rfl,e⟩ <;> refine ⟨k,rfl,?_⟩
  · rwa [List.getElem?_append_left (show k < (letters w).length from h)] at e
  rwa [List.getElem?_append_left (show k < (letters w).length from h)]

theorem future (h : headAt w<i) : Paid (w++t) i ↔ Paid t (i-headAt w) := by
  unfold headAt at *
  simp only [Paid,letters_append]
  constructor
  · rintro ⟨k,rfl,e⟩
    rw [List.getElem?_append_right (by omega)] at e
    exact ⟨_,by omega,e⟩
  · rintro ⟨k,r,e⟩
    exact ⟨i-1,by omega,by
      rw [List.getElem?_append_right (by omega),show i-1-(letters w).length=k by omega]
      exact e⟩

theorem clear_tag (x : Tape α M D d) : ¬Paid (plain x) i := by
  rintro ⟨k,_,e⟩
  simp only [plain,relabel_letters,List.getElem?_map,Option.map_map] at e
  cases r : (letters x)[k]? <;> simp [r] at e

theorem full (x : Tape α M D d) : Paid (w++plain x) i ↔ Paid w i := by
  by_cases h : i≤headAt w
  · exact past h
  rw [future (Nat.lt_of_not_ge h)]
  exact ⟨fun y => (clear_tag _ y).elim,fun y => (h y.bounds.2).elim⟩

theorem written (x : Tape α M D d) (a : α) :
    Paid (finish (x++[.letter a])) i ↔ i=headAt x+1 := by
  rw [finish_add]
  by_cases h : i≤headAt (plain x)
  · rw [past h]
    rw [plain_head] at h
    exact ⟨fun e => (clear_tag _ e).elim,fun e => False.elim (by omega)⟩
  rw [future (Nat.lt_of_not_ge h),plain_head]
  rw [plain_head] at h
  constructor
  · intro e
    have m : 0<i-headAt x ∧ i-headAt x≤1 := e.bounds
    omega
  intro e
  exact ⟨0,by omega,rfl⟩

theorem added (w : Journal α M D d) (x : Tape α M D d) (a : α) :
    Paid (w++finish (x++[.letter a])) i ↔ Paid w i ∨ i=headAt w+headAt x+1 := by
  by_cases h : i≤headAt w
  · rw [past h]
    exact ⟨Or.inl,fun k => k.elim id (fun _ => False.elim (by omega))⟩
  rw [future (Nat.lt_of_not_ge h),written]
  exact ⟨fun _ => Or.inr (by omega),fun k => k.elim (fun e => (h e.bounds.2).elim)
    (fun _ => by omega)⟩

theorem atEnd : Paid w (headAt w) ↔ ∃ u a, letters w=u++[(a,true)] := by
  unfold headAt
  constructor
  · rintro ⟨k,l,e⟩
    obtain ⟨⟨a,b⟩,m,rfl⟩ := Option.map_eq_some_iff.mp e
    refine ⟨(letters w).take k,a,?_⟩
    have c := List.drop_eq_getElem_cons (l:=letters w) (i:=k) (by omega)
    have u := List.getElem?_eq_some_iff.mp m
    rw [u.choose_spec,List.drop_eq_nil_of_le (Nat.le_of_eq l)] at c
    rw [← c,List.take_append_drop]
  · rintro ⟨u,a,e⟩
    rw [e]
    exact ⟨u.length,by simp,by rw [e,List.getElem?_append_right (by omega)];simp⟩

theorem paid : Marked (Paid (α:=α) (M:=M) (D:=D) (d:=d)) := by
  have h : Observable (fun x : List (α × Bool) => ∃ u a, x=u++[(a,true)]) := by
    apply ((Observable.fixed True).plus (Observable.headed
      (fun b : α × Bool => b.2=true) Observable.empty_word)).iff
    intro x
    constructor
    · rintro ⟨u,v,rfl,_,⟨⟨a,b⟩,y,rfl,k,rfl⟩⟩
      change b=true at k
      subst b
      exact ⟨u,a,rfl⟩
    rintro ⟨u,a,rfl⟩
    exact ⟨_,_,rfl,trivial,_,[],rfl,rfl,rfl⟩
  apply (Bilateral.left (h.via Passes.letters)).iff
  intro x y
  rw [past (Nat.le_refl _),atEnd]

end Journal
end
end GSH.Mixed.Cold
