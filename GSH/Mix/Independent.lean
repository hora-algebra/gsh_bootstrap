module

public import GSH.Mix.Tally

@[expose] public section

/-!
An elementary selection argument for a one-reference-per-name graph.
The target set need not come with its own enumeration. The blank name
contributes no conflict.
-/

set_option autoImplicit false
namespace GSH.Mix.Selection

variable {A : Type} {n : Nat} {P : A → Prop} {f : A → Option A}

theorem enough (big : ¬Small P n) :
    ∃ l : List A, l.Nodup ∧ l.length=n+1 ∧ ∀ x, x ∈ l → P x := by
  induction n with
  | zero =>
    have ex : ∃ x, P x := by
      by_cases e : ∃ x, P x
      · exact e
      · exact False.elim (big (Small.empty (fun x a => e ⟨x,a⟩)))
    obtain ⟨x,hx⟩ := ex
    exact ⟨[x],by simp,by simp,by simpa⟩
  | succ n ih =>
    obtain ⟨l,nd,len,all⟩ := ih (fun h => big (h.mono (by omega)))
    have fresh : ∃ x, P x ∧ x ∉ l := by
      by_cases e : ∃ x, P x ∧ x ∉ l
      · exact e
      · exact False.elim (big ⟨l,by omega,fun x a =>
          Classical.byContradiction (fun no => e ⟨x,a,no⟩)⟩)
    obtain ⟨x,hx,absent⟩ := fresh
    refine ⟨x::l,List.nodup_cons.mpr ⟨absent,nd⟩,by simp [len],?_⟩
    intro y mem
    rcases List.mem_cons.mp mem with eq | m
    · exact eq.symm ▸ hx
    · exact all y m

structure Free (P : A → Prop) (f : A → Option A) (n : Nat) (l : List A) : Prop where
  nodup : l.Nodup
  size : l.length=n
  selected : ∀ x, x ∈ l → P x
  avoids : ∀ x y, x ∈ l → y ∈ l → f x ≠ some y

theorem prune (proper : ∀ x, P x → f x ≠ some x)
    (bounded : ∀ x, Small (fun y => P y ∧ f y=some x) 13)
    (big : 0<n → ¬Small P (15*n-1)) :
    ∃ l, Free P f n l := by
  induction n generalizing P with
  | zero => exact ⟨[],⟨by simp,rfl,by simp,by simp⟩⟩
  | succ n ih =>
    have e : ∃ x, P x := by
      by_cases yes : ∃ x, P x
      · exact yes
      · exact False.elim (big (by omega) (Small.empty (fun x hx => yes ⟨x,hx⟩)))
    obtain ⟨x,hx⟩ := e
    let Q := fun y => P y ∧ y≠x ∧ f x ≠ some y ∧ f y ≠ some x
    have remove : Small (fun y => y=x ∨ f x=some y ∨ P y ∧ f y=some x) 15 := by
      have one : Small (fun y => y=x) 1 := Small.unique (fun _ _ a b => a.trans b.symm)
      have two : Small (fun y => f x=some y) 1 := Small.unique
        (fun _ _ a b => Option.some.inj (a.symm.trans b))
      exact one.or (two.or (bounded x))
    have core : 0<n → ¬Small Q (15*n-1) := by
      intro pn rest
      apply big (by omega)
      rw [show 15*(n+1)-1=15*n-1+15 by omega]
      apply (rest.or remove).implies
      intro y hy
      by_cases same : y=x
      · exact Or.inr (Or.inl same)
      by_cases forward : f x=some y
      · exact Or.inr (Or.inr (Or.inl forward))
      by_cases back : f y=some x
      · exact Or.inr (Or.inr (Or.inr ⟨hy,back⟩))
      exact Or.inl ⟨hy,same,forward,back⟩
    obtain ⟨l,q⟩ := ih (P := Q) (fun y h => proper y h.1)
      (fun y => (bounded y).implies (fun z h => ⟨h.1.1,h.2⟩)) core
    have fresh : x ∉ l := fun h => (q.selected x h).2.1 rfl
    refine ⟨x::l,List.nodup_cons.mpr ⟨fresh,q.nodup⟩,?_,?_,?_⟩
    · rw [List.length_cons,q.size]
    · intro y hy
      rcases List.mem_cons.mp hy with eq | mem
      · exact eq.symm ▸ hx
      · exact (q.selected y mem).1
    · intro y z hy hz
      rcases List.mem_cons.mp hy with eq | ym
      · subst y
        rcases List.mem_cons.mp hz with e | zm
        · subst z
          exact proper x hx
        · exact (q.selected z zm).2.2.1
      · rcases List.mem_cons.mp hz with e | zm
        · subst z
          exact (q.selected y ym).2.2.2
        · exact q.avoids _ _ ym zm

theorem fourteen (proper : ∀ x, P x → f x ≠ some x) (big : ¬Small P 209) :
    ∃ l, Free P f 14 l := by
  by_cases busy : ∃ x, ¬Small (fun y => P y ∧ f y=some x) 13
  · obtain ⟨x,full⟩ := busy
    obtain ⟨l,nd,len,all⟩ := enough full
    refine ⟨l,nd,len,fun y hy => (all y hy).1,?_⟩
    intro y z hy hz conflict
    have eq := Option.some.inj (conflict.symm.trans (all y hy).2)
    subst z
    exact proper x (all x hz).1 (all x hz).2
  · exact prune (n := 14) proper (fun x =>
      Classical.byContradiction fun h => busy ⟨x,h⟩) (fun _ => big)

end GSH.Mix.Selection

