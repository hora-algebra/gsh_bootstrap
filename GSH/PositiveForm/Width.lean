import GSH.PositiveForm.Sparse
import GSH.Unary

/-!
# Sharpness of the number of factors in each intersection

On the two-letter alphabet, consider words with an even number of true
letters. They have ordinary star height two. Even allowing a separate
dictionary per term, one positive side per term cannot suffice universally.
-/

set_option autoImplicit false
namespace GSH.PositiveForm

def evenMarked : Lang Bool := fun w => w.count true % 2 = 0

private def countMachine : Machine Bool Bool where
  update b a := if a then !b else b
  start := true
  accepts b := b = true

theorem even_regular : Regular evenMarked := by
  refine ⟨Bool,countMachine,⟨[false,true],by intro b; cases b <;> simp⟩,?_⟩
  have run (w : Word Bool) (b : Bool) : w.foldl countMachine.update b =
      if w.count true % 2 = 0 then b else !b := by
    induction w generalizing b with
    | nil => rfl
    | cons a w ih =>
      rw [List.foldl_cons, ih]
      cases a with
      | false => simp [countMachine]
      | true =>
        simp only [countMachine, List.count_cons, BEq.rfl, ↓reduceIte, Bool.not_not]
        split <;> split <;> first | rfl | omega
  apply GSH.ext
  intro w
  change w.count true % 2 = 0 ↔ w.foldl countMachine.update true = true
  rw [run]
  simp

theorem even_not_star_free : ¬ AtMost 0 evenMarked := by
  intro h
  obtain ⟨n, stable⟩ := starFree_stable true h
  have eq := stable (2*n) (2*n+1) (by omega) (by omega)
  simp only [evenMarked, List.count_replicate_self] at eq
  omega

private theorem maxLetters (P : List (Expr Bool)) :
    ∃ g, ∀ e ∈ P, letters e ≤ g := by
  induction P with
  | nil => exact ⟨0, by simp⟩
  | cons e P ih =>
    obtain ⟨g,hg⟩ := ih
    refine ⟨letters e+g, ?_⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · omega
    · exact Nat.le_trans (hg f hf) (by omega)

theorem no_positive_cover :
    ¬ ∃ P : List (Expr Bool),
      (∀ e ∈ P, e.ComplementFree ∧ e.height ≤ 1) ∧
      (∀ w, evenMarked w ↔ ∃ e ∈ P, e.eval w) := by
  rintro ⟨P, size, cover⟩
  obtain ⟨g,bound⟩ := maxLetters P
  obtain ⟨w,sp,eq⟩ := Sparse.many g (2*(g+1))
  have hw : evenMarked w := by unfold evenMarked; omega
  obtain ⟨e,he,mem⟩ := (cover w).mp hw
  have le := bound e he
  obtain ⟨pos,ht⟩ := size e he
  obtain ⟨v,hv,short⟩ := lower_count e pos ht mem (sp.shrink le) (by omega)
  have odd := (cover v).mpr ⟨e,he,hv⟩
  unfold evenMarked at hw odd
  omega

theorem no_single_side :
    ¬ ∃ P : List (List (Word Bool) × Side Bool),
      ∀ w, evenMarked w ↔ ∃ p ∈ P, side p.1 p.2 w := by
  rintro ⟨P, hP⟩
  apply no_positive_cover
  refine ⟨P.map (fun p => sideExpr p.1 p.2), ?_, ?_⟩
  · intro e he
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp he
    obtain ⟨pos,ht,_⟩ := sideExpr_spec p.1 p.2
    exact ⟨pos,ht⟩
  · intro w
    rw [hP]
    constructor
    · rintro ⟨p,hp,h⟩
      refine ⟨_, List.mem_map_of_mem hp, ?_⟩
      rw [(sideExpr_spec p.1 p.2).2.2]
      exact h
    · rintro ⟨e,he,h⟩
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
      exact ⟨p,hp,by rwa [← (sideExpr_spec p.1 p.2).2.2]⟩

/-- Ordinary expression (a + b a* b)*, with false denoting a. -/
def parityExpr : Expr Bool :=
  .star (.sum (.atom false) (.cat (.atom true) (.cat (.star (.atom false)) (.atom true))))

private abbrev Unmarked : Lang Bool := Iter (fun w => w = [false])

private def tile : Lang Bool := fun w => w = [false] ∨
    ∃ p, Unmarked p ∧ w = true :: (p ++ [true])

private theorem tiles : parityExpr.eval = Iter tile := by
  let term : Expr Bool :=
    .sum (.atom false) (.cat (.atom true) (.cat (.star (.atom false)) (.atom true)))
  have eq : term.eval = tile := by
    apply GSH.ext
    intro w
    simp [term, Expr.eval, tile, Unmarked, either, join]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨_,⟨p,hp,rfl⟩,eq⟩
      exact ⟨p,hp,eq⟩
    · rintro ⟨p,hp,eq⟩
      exact ⟨_,⟨p,hp,rfl⟩,eq⟩
  change Iter term.eval = _
  rw [eq]

private theorem even_of_tiles {w : Word Bool} (h : Iter tile w) : evenMarked w := by
  have zeros {v : Word Bool} (hv : Unmarked v) : v.count true = 0 := by
    induction hv with
    | nil => rfl
    | cons e _ ih => simp [e,ih]
  unfold evenMarked
  induction h with
  | nil => rfl
  | @cons p w hp _ ih =>
    rcases hp with rfl | ⟨v,hv,rfl⟩
    · simpa using ih
    · simp [zeros hv]
      omega

private theorem tiles_of_even (w : Word Bool) :
    (w.count true % 2 = 0 → Iter tile w) ∧
    (w.count true % 2 = 1 → ∃ u v, Unmarked u ∧ Iter tile v ∧ w = u ++ true :: v) := by
  induction w with
  | nil => exact ⟨fun _ => .nil,by simp⟩
  | cons a w ih =>
    cases a with
    | false =>
      rw [show (false :: w).count true = w.count true by simp]
      refine ⟨fun h => Iter.cons (p:=[false]) (.inl rfl) (ih.1 h), ?_⟩
      intro h
      obtain ⟨u,v,hu,hv,rfl⟩ := ih.2 h
      exact ⟨false :: u,v,Iter.cons (p:=[false]) rfl hu,hv,rfl⟩
    | true =>
      simp only [List.count_cons, BEq.rfl, ↓reduceIte]
      constructor
      · intro h
        obtain ⟨u,v,hu,hv,rfl⟩ := ih.2 (by omega)
        have body : tile (true :: (u ++ [true])) := Or.inr ⟨u,hu,rfl⟩
        simpa using Iter.cons body hv
      · intro h
        exact ⟨[], w, .nil, ih.1 (by omega), rfl⟩

theorem ordinary_two :
    (∃ e : Expr Bool, e.ComplementFree ∧ e.height = 2 ∧ e.eval = evenMarked) ∧
    (∀ e : Expr Bool, e.ComplementFree → e.eval = evenMarked → 2 ≤ e.height) := by
  constructor
  · refine ⟨parityExpr,by simp [parityExpr,Expr.ComplementFree],rfl,?_⟩
    rw [tiles]
    apply GSH.ext
    exact fun w => ⟨even_of_tiles,(tiles_of_even w).1⟩
  · intro e pos eq
    by_cases low : 2 ≤ e.height
    · exact low
    apply False.elim
    exact no_positive_cover ⟨[e],by simp [pos,show e.height ≤ 1 by omega], by simp [eq]⟩

/-- A finite union of intersections with at most k positive sides per term.
All sides use the same finite dictionary. An empty intersection accepts
all words and an empty union accepts none. -/
def AtWidth {A : Type} (k : Nat) (L : Lang A) : Prop :=
  ∃ (D : List (Word A)) (P : List (List (Side A))),
    (∀ t ∈ P, t.length ≤ k) ∧
    ∀ w, L w ↔ ∃ t ∈ P, ∀ s ∈ t, side D s w

theorem width_lower {k : Nat} (h : AtWidth k evenMarked) : 2 ≤ k := by
  by_cases le : 2 ≤ k
  · exact le
  obtain ⟨D,P,size,cover⟩ := h
  have nonempty : [] ∉ P := by
    intro mem
    have h := (cover [true]).mpr ⟨[],mem,by simp⟩
    contradiction
  have single (t : List (Side Bool)) (ht : t ∈ P) : ∃ s, t = [s] := by
    have small := size t ht
    cases t with
    | nil => contradiction
    | cons s t =>
      cases t with
      | nil => exact ⟨s,rfl⟩
      | cons u us => simp only [List.length_cons] at small; omega
  apply False.elim
  apply no_single_side
  refine ⟨P.flatten.map (fun s => (D,s)), ?_⟩
  intro w
  rw [cover]
  constructor
  · rintro ⟨t,ht,yes⟩
    obtain ⟨s,rfl⟩ := single t ht
    have mem : s ∈ P.flatten := List.mem_flatten.mpr ⟨_,ht,List.mem_cons_self⟩
    exact ⟨(D,s),List.mem_map_of_mem mem,yes s List.mem_cons_self⟩
  · rintro ⟨p,hp,yes⟩
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hp
    obtain ⟨t,ht,mem⟩ := List.mem_flatten.mp hs
    obtain ⟨u,rfl⟩ := single t ht
    have eq : s = u := List.mem_singleton.mp mem
    subst s
    exact ⟨_,ht,by simpa using (show side D u w from yes)⟩

end GSH.PositiveForm
