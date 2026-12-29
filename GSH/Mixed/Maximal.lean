module

public import GSH.Mixed.Regions

@[expose] public section

/-!
A maximal separated family of the remaining hard supports.
Pairwise separation of selected small supports is imposed on
the raw geometry, not on placements chosen in these supports.
-/
set_option autoImplicit false
namespace GSH.Mixed.Layout
open Barrier
open scoped Classical
noncomputable section
variable {g : RawScale} {N : Nat} (W : Layout g N) {x y : Barrier}
  {l m : List Barrier}

structure Selected (m l : List Barrier) : Prop where
  sub : l.Sublist m
  allBig : ∀ a, a ∈ m → a.bulky → a ∈ l
  good : ∀ a, a ∈ l → W.Offers (.low a)
  spaced : l.Pairwise (fun a b =>
    a.bulky ∧ b.bulky ∨ Separate g a b)
  close : ∀ a, a ∈ m → W.Offers (.low a) → a ∈ l ∨ ∃ b, b ∈ l ∧ ¬Separate g a b

variable {W}

theorem Selected.criterion (s : W.Selected m l) (inW : x ∈ W.barriers)
    (big : x.bulky) : W.Offers (.low x) ∧ ∀ b, b ∈ l →
    x.bulky ∧ b.bulky ∨ Separate g x b := by
  refine ⟨⟨inW,by simp [big]⟩,?_⟩
  intro b member
  cases h : b.bulky with
  | true => exact Or.inl ⟨big,rfl⟩
  | false =>
    have ok : b ∈ W.barriers ∧ (b.bulky=false → _) := s.good b member
    exact Or.inr (Or.symm ((ok.2 h).2 _ inW big))

theorem Selected.more (s : W.Selected m l) (ok : W.Offers (.low x))
    (clear : ∀ b, b ∈ l → x.bulky ∧ b.bulky ∨ Separate g x b) :
    W.Selected (x::m) (x::l) := by
  refine ⟨s.sub.cons_cons _,?_,?_,List.pairwise_cons.mpr ⟨clear,s.spaced⟩,?_⟩
  · intro a member big
    rcases List.mem_cons.mp member with eq|tail
    · exact eq ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (s.allBig _ tail big)
  · intro a member
    rcases List.mem_cons.mp member with rfl|tail
    · exact ok
    · exact s.good _ tail
  · intro a member offer
    rcases List.mem_cons.mp member with rfl|tail
    · exact Or.inl List.mem_cons_self
    rcases s.close _ tail offer with present|⟨b,used,no⟩
    · exact Or.inl (List.mem_cons_of_mem _ present)
    · exact Or.inr ⟨b,List.mem_cons_of_mem _ used,no⟩

theorem Selected.skip (s : W.Selected m l) (inW : x ∈ W.barriers)
    (notOK : ¬(W.Offers (.low x) ∧ ∀ b, b ∈ l →
      x.bulky ∧ b.bulky ∨ Separate g x b)) :
    W.Selected (x::m) l := by
  refine ⟨s.sub.cons _,?_,s.good,s.spaced,?_⟩
  · intro a member big
    rcases List.mem_cons.mp member with rfl|tail
    · exact False.elim (notOK (s.criterion inW big))
    · exact s.allBig _ tail big
  · intro a member offer
    rcases List.mem_cons.mp member with eq|tail
    · subst a
      right
      apply Classical.byContradiction
      intro none
      exact notOK ⟨offer,fun b used => Or.inr (Classical.byContradiction (fun close =>
        none ⟨b,used,close⟩))⟩
    · exact s.close _ tail offer

theorem exists_subfamily (inside : m ⊆ W.barriers) : ∃ l, W.Selected m l := by
  induction m with
  | nil => exact ⟨[],List.Sublist.refl _,by simp,by simp,by simp,by simp⟩
  | cons x m ih =>
    obtain ⟨l,s⟩ := ih (fun _ member => inside (List.mem_cons_of_mem x member))
    by_cases good : W.Offers (.low x) ∧ ∀ b, b ∈ l →
        x.bulky ∧ b.bulky ∨ Separate g x b
    · exact ⟨_,s.more good.1 good.2⟩
    · exact ⟨_,s.skip (inside List.mem_cons_self) good⟩

theorem maximal (W : Layout g N) : ∃ l, W.Selected W.barriers l :=
  exists_subfamily (fun _ m => m)
end
end GSH.Mixed.Layout
