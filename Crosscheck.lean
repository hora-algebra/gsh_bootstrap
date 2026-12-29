import GSH.PositiveForm.Occurrences

/-!
Independent semantic interface. No Mathlib. The public conclusions
`no_hypotheses` and `two_tests` use natural alphabet/state sizes and folds.
In `Level true` the only Boolean operations are union and complement.
In `Level false` they are union and intersection (intermediate star height).
In both cases concatenation is ordinary word concatenation and the star is
flattening a finite sequence of nonempty words, including the empty sequence.
-/
set_option autoImplicit false
namespace Crosscheck

variable {A : Type}

def Many (L : List A → Prop) (w : List A) : Prop :=
  ∃ parts : List (List A), parts.flatten = w ∧ ∀ u ∈ parts, u ≠ [] ∧ L u

def Cat (L K : List A → Prop) (w : List A) : Prop :=
  ∃ u, L u ∧ ∃ v, K v ∧ u ++ v = w

inductive Level (c : Bool) : Nat → (List A → Prop) → Prop
  | zero {n} : Level c n (fun _ => False)
  | one {n} : Level c n (fun w => w = [])
  | letter {n} (a : A) : Level c n (fun w => w = [a])
  | union {n L K} : Level c n L → Level c n K → Level c n (fun w => L w ∨ K w)
  | prod {n L K} : Level c n L → Level c n K → Level c n (Cat L K)
  | compl {n L} : c = true → Level c n L → Level c n (fun w => ¬L w)
  | inter {n L K} : c = false → Level c n L → Level c n K → Level c n (fun w => L w ∧ K w)
  | loop {n L} : Level c n L → Level c (n+1) (Many L)

theorem cat_eq (L K : List A → Prop) : Cat L K = GSH.join L K := by
  funext w
  apply propext
  constructor
  · rintro ⟨u,hu,v,hv,eq⟩
    exact ⟨u,v,hu,hv,eq.symm⟩
  · rintro ⟨u,v,hu,hv,eq⟩
    exact ⟨u,hu,v,hv,eq.symm⟩

theorem many_eq (L : List A → Prop) : Many L = GSH.Iter L := by
  funext w
  apply propext
  constructor
  · rintro ⟨parts,rfl,all⟩
    induction parts with
    | nil => exact .nil
    | cons u us ih =>
      rw [List.flatten_cons]
      exact .cons (all u List.mem_cons_self).2
        (ih fun v hv => all _ (List.mem_cons_of_mem u hv))
  · intro it
    induction it with
    | nil => exact ⟨[],rfl,by simp⟩
    | @cons p w hp _ ih =>
      by_cases empty : p = []
      · subst p
        exact ih
      obtain ⟨parts,rfl,h⟩ := ih
      refine ⟨p :: parts,List.flatten_cons,?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | tail
      · exact ⟨empty,hp⟩
      · exact h _ tail

theorem forget {L : List A → Prop} {c : Bool} {n : Nat}
    (b : Level c n L) : GSH.AtMost n L := by
  induction b with
  | zero => exact .empty
  | one => exact ⟨.eps,Nat.zero_le _,rfl⟩
  | letter a => exact ⟨.atom a,Nat.zero_le _,rfl⟩
  | union _ _ l r => exact l.sum r
  | prod _ _ l r => rw [cat_eq]; exact l.cat r
  | compl _ _ l => exact l.compl
  | inter _ _ _ l r => exact l.inter r
  | loop _ l => rw [many_eq]; exact l.star

theorem build (e : GSH.Expr A) {n : Nat} {c : Bool} (cost : e.height ≤ n)
    (pos : c = false → e.ComplementFree) : Level c n e.eval := by
  induction e generalizing n with
  | empty => exact .zero
  | eps => exact .one
  | atom a => exact .letter a
  | sum e f le lf =>
    change max e.height f.height ≤ n at cost
    exact .union (le (by omega) fun q => (pos q).1) (lf (by omega) fun q => (pos q).2)
  | cat e f le lf =>
    change max e.height f.height ≤ n at cost
    change Level c n (GSH.join _ _)
    rw [← cat_eq]
    exact .prod (le (by omega) fun q => (pos q).1) (lf (by omega) fun q => (pos q).2)
  | compl e le =>
    cases c with
    | false => exact False.elim (pos rfl)
    | true => exact .compl rfl (le cost (by simp))
  | star e le =>
    change e.height + 1 ≤ n at cost
    change Level c n (GSH.Iter _)
    rw [← many_eq]
    cases n with
    | zero => omega
    | succ k => exact .loop (le (by omega) pos)

theorem same_height (L : List A → Prop) (n : Nat) :
    Level true n L ↔ GSH.AtMost n L := by
  refine ⟨forget, ?_⟩
  rintro ⟨e,hn,rfl⟩
  exact build e hn (by simp)

theorem unary :
    Level true 1 (fun w : List Unit => w.length % 2 = 0) ∧
    ¬ Level true 0 (fun w : List Unit => w.length % 2 = 0) := by
  have eq : (fun w : List Unit => w.length % 2 = 0) = GSH.pairs () := by
    funext w
    apply propext
    refine ⟨fun h => ?_,GSH.pairs_even ()⟩
    have rep : w = List.replicate (2 * (w.length / 2)) () := by
      rw [show 2 * (w.length / 2) = w.length by omega]
      exact List.eq_replicate_of_mem fun _ _ => rfl
    rw [rep]
    exact GSH.pairs_mem _ _
  rw [eq, same_height, same_height]
  exact GSH.sharp ()

def Test (D P B E : List (List A)) (w : List A) : Prop :=
  w ∈ E ∨ ∃ p ∈ P, ∃ b ∈ B, ∃ chunks : List (List A),
    (∀ u ∈ chunks, u ≠ [] ∧ u ∈ D) ∧ w = p ++ chunks.flatten ++ b

theorem side_eq (D P B E : List (List A)) :
    Test D P B E = GSH.PositiveForm.side D ⟨E,P,B⟩ := by
  funext w
  apply propext
  unfold GSH.PositiveForm.side GSH.either
  rw [← many_eq]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨p,hp,b,hb,cs,h,rfl⟩
    exact ⟨p,_,hp,⟨cs.flatten,b,⟨cs,rfl,h⟩,hb,rfl⟩,List.append_assoc ..⟩
  · rintro ⟨p,v,hp,⟨z,b,⟨cs,rfl,h⟩,hb,rfl⟩,rfl⟩
    exact ⟨p,hp,b,hb,cs,h,(List.append_assoc ..).symm⟩

theorem one_test (D P B E : List (List A)) : Level false 1 (Test D P B E) := by
  obtain ⟨pos,low,e⟩ := GSH.PositiveForm.sideExpr_spec D ⟨E,P,B⟩
  rw [side_eq,←e]
  exact build _ low (fun _ => pos)

variable {a q : Nat} (step : Fin q → Fin a → Fin q) (start : Fin q)

private theorem complete (m : Nat) (i : Fin m) : i ∈ List.finRange m := by
  have h : i.val < (List.finRange m).length := by simp
  exact List.mem_iff_getElem.mpr ⟨_,h, by ext; simp⟩

private theorem listed (m : Nat) : GSH.Listed (Fin m) :=
  ⟨List.finRange m,complete m⟩

def optimum (F : Fin q → Bool) : Nat :=
  let C : GSH.Machine (Fin a) (Fin q) := ⟨step,start,fun r => F r = true⟩
  letI : DecidablePred C.accepts := fun r => decEq (F r) true
  GSH.Decision.height C (List.finRange a) (List.finRange q)

theorem raw_minimum (F : Fin q → Bool) (n : Nat) :
    Level true n (fun w : List (Fin a) => F (w.foldl step start) = true) ↔
      optimum step start F ≤ n := by
  let C : GSH.Machine (Fin a) (Fin q) := ⟨step,start,fun r => F r = true⟩
  letI : DecidablePred C.accepts := fun r => decEq (F r) true
  exact (same_height _ _).trans (GSH.exact_height C (complete a) (complete q) n)

theorem criterion (F : Fin q → Bool) :
    Level true 0 (fun w : List (Fin a) => F (w.foldl step start) = true) ↔
      ∀ x y z : List (Fin a),
      F ((x ++ (List.replicate q y).flatten ++ z).foldl step start) = true ↔
      F ((x ++ (List.replicate (q+1) y).flatten ++ z).foldl step start) = true := by
  let C : GSH.Machine (Fin a) (Fin q) := ⟨step,start,fun r => F r = true⟩
  letI : DecidablePred C.accepts := fun r => decEq (F r) true
  have eq : optimum step start F ≤ 0 ↔
      GSH.Decision.test C (List.finRange a) (List.finRange q) = true := by
    change GSH.Decision.height C (List.finRange a) (List.finRange q) ≤ 0 ↔ _
    rw [GSH.Decision.height]
    cases GSH.Decision.test C (List.finRange a) (List.finRange q) <;> decide
  rw [raw_minimum,eq,GSH.Decision.test_iff C (complete a) (complete q), List.length_finRange]
  constructor
  · exact fun h x y z => (GSH.Decision.agrees_iff C x y z q).mp (h x y z)
  · exact fun h x y z => (GSH.Decision.agrees_iff C x y z q).mpr (h x y z)

theorem two_tests :
    ∃ D P : List (List (Fin a)), ∀ F : Fin q → Bool, ∃ B E : Bool → List (List (Fin a)),
      ∀ w : List (Fin a),
      (Test D P (B false) (E false) w ∨ Test D P (B true) (E true) w) ∧
      (F (w.foldl step start) = true ↔
        Test D P (B false) (E false) w ∧ Test D P (B true) (E true) w) := by
  let C : GSH.Machine (Fin a) (Fin q) := ⟨step,start,fun _ => False⟩
  obtain ⟨D,P,h⟩ := GSH.PositiveForm.cover (listed a) (listed q) C
  refine ⟨D,P,fun F => ?_⟩
  obtain ⟨E,B,k⟩ := h F
  refine ⟨B,E,fun w => ?_⟩
  rw [side_eq,side_eq]
  exact k w

theorem no_hypotheses (F : Fin q → Bool) :
    Level true 1 (fun w : List (Fin a) => F (w.foldl step start) = true) ∧
    Level false 1 (fun w : List (Fin a) => F (w.foldl step start) = true) := by
  let C : GSH.Machine (Fin a) (Fin q) := ⟨step,start,fun r => F r = true⟩
  constructor
  · exact (same_height _ _).mpr
      (GSH.generalized_star_height (listed a) C.lang ⟨_,C,listed q,rfl⟩)
  · obtain ⟨D,P,h⟩ := two_tests step start
    obtain ⟨B,E,k⟩ := h F
    rw [show (fun w : List (Fin a) => F (w.foldl step start) = true) =
        (fun w => Test D P (B false) (E false) w ∧ Test D P (B true) (E true) w)
        from funext fun w => propext (k w).2]
    exact .inter rfl (one_test ..) (one_test ..)

private theorem one_word (w : List A) : Level false 0 (fun u => u = w) := by
  induction w with
  | nil => exact .one
  | cons a w ih =>
    have e : (fun u => u = a :: w) =
        Cat (fun u => u = [a]) (fun u => u = w) := by
      funext u
      simp [Cat,eq_comm]
    rw [e]
    exact .prod (.letter a) ih

private theorem small {L : List A → Prop} {n : Nat} (h : Level false n L) (hn : n=0) :
    ∃ xs : List (List A), ∀ w, L w ↔ w ∈ xs := by
  classical
  induction h with
  | zero => exact ⟨[],by simp⟩
  | one => exact ⟨[[]],by simp⟩
  | letter a => exact ⟨[[a]],by simp⟩
  | union _ _ i j =>
    obtain ⟨us,lu⟩ := i hn
    obtain ⟨vs,lv⟩ := j hn
    exact ⟨us ++ vs,by simp [lu,lv]⟩
  | prod _ _ i j =>
    obtain ⟨us,lu⟩ := i hn
    obtain ⟨vs,lv⟩ := j hn
    exact ⟨us.flatMap (fun u => vs.map (fun v => u ++ v)),by simp [Cat,lu,lv]⟩
  | compl e _ _ => contradiction
  | inter _ _ _ i j =>
    obtain ⟨us,lu⟩ := i hn
    obtain ⟨vs,lv⟩ := j hn
    exact ⟨us.filter (fun u => decide (u ∈ vs)),by simp [lu,lv]⟩
  | loop _ _ => contradiction

theorem intermediate_zero (L : List A → Prop) :
    Level false 0 L ↔ ∃ xs : List (List A), ∀ w, L w ↔ w ∈ xs := by
  refine ⟨fun h => small h rfl,?_⟩
  rintro ⟨xs,h⟩
  rw [show L = fun w => w ∈ xs from funext fun w => propext (h w)]
  clear h
  induction xs with
  | nil => simp only [List.not_mem_nil]; exact .zero
  | cons x xs ih => simp only [List.mem_cons]; exact .union (one_word x) ih

/-- Extract the complete finite-list formulation of Theorem 29.1, including
the empty alphabet. The action and monoid laws are the project's structures. -/
theorem affine {M V : Type} (T : GSH.Avoider.Action A M V) (laws : GSH.Mixed.Laws T)
    (ha : GSH.Listed A) (hm : GSH.Listed M) (hv : GSH.Listed V) :
    ∃ (D : List (List A)) (P B : V → List (List A)) (E : V → V → List (List A))
      (γ : List A → V), ∀ x y w,
      Test D (P x) (B y) (E x y) w ↔ y = T.plus (T.act x (T.prod w)) (γ w) := by
  classical
  by_cases inhabited : Nonempty A
  · obtain ⟨I,n,S,γ,bd,graph⟩ := (GSH.uniform_construction inhabited ha hm hv T laws).graph
    obtain ⟨alphabet,h⟩ := ha
    let words (K : List A → Prop) := (GSH.boundedWords alphabet n).filter (fun w => decide (K w))
    have finite (K : List A → Prop) (p : ∀ w, K w → w.length ≤ n) : (fun w => w ∈ words K) = K := by
      funext w
      simp only [words,List.mem_filter,decide_eq_true_eq]
      exact propext ⟨And.right,fun k => ⟨GSH.mem_boundedWords h (p _ k), k⟩⟩
    refine ⟨words S.dictionary,fun x => words (S.send (.inl x)),fun y => words (S.last y),
      fun x y => words (S.finish (.inl x) y),γ,fun x y w => ?_⟩
    have dict := finite S.dictionary (by
      rintro v (⟨r,hr⟩|hp)
      · exact bd.send (.inr r) v hr
      · exact bd.pad v hp)
    have last := finite (S.last y) (by
      rintro v ⟨r,hr⟩
      exact bd.finish (.inr r) y v hr)
    rw [side_eq]
    change GSH.either (fun v => v ∈ words (S.finish (.inl x) y))
      (GSH.join (fun v => v ∈ words (S.send (.inl x))) (GSH.join
        (GSH.Iter (fun v => v ∈ words S.dictionary)) (fun v => v ∈ words (S.last y)))) w ↔ _
    rw [dict,last,finite _ (bd.send (.inl x)),finite _ (bd.finish (.inl x) y)]
    exact graph x y w
  · refine ⟨[],fun _ => [],fun _ => [],fun x y => if y=x then [[]] else [],
       fun _ => T.zero,fun x y w => ?_⟩
    cases w with
    | nil => by_cases e : y=x <;> simp [Test,T.nil,T.id,T.origin,e]
    | cons a _ => exact (inhabited ⟨a⟩).elim

/-- The alternative grammar with intersection in place of complement. -/
theorem regular_iff_intermediate (ha : GSH.Listed A) (L : List A → Prop) :
    GSH.Regular L ↔ Level false 1 L := by
  refine ⟨fun reg => ?_,fun h => GSH.regular_of_bound (forget h)⟩
  obtain ⟨D,P,E,B,k⟩ := GSH.single_intersection ha L reg
  have eq : L = (fun w => Test D P (B false) (E false) w ∧
      Test D P (B true) (E true) w) := by
    rw [side_eq,side_eq]
    exact funext fun w => propext (k w).2
  rw [eq]
  exact .inter rfl (one_test ..) (one_test ..)

#print GSH.either
#print GSH.neg
#print GSH.join
#print GSH.Avoider.Action
#print GSH.Mixed.Laws
#print GSH.Mixed.Onto
#check regular_iff_intermediate
#print axioms regular_iff_intermediate
#check intermediate_zero
#check affine
#print axioms intermediate_zero
#print axioms affine
#print Level
#print Many
#print Cat
#print Test
#check same_height
#print optimum
#check raw_minimum
#check criterion
#print axioms raw_minimum
#print axioms criterion
#check two_tests
#check no_hypotheses
#check unary
#print axioms many_eq
#print axioms same_height
#print axioms two_tests
#print axioms no_hypotheses
#print axioms unary

end Crosscheck
