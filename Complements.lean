import GSH.PositiveForm.Occurrences

/-!
# Sharpness of the number of complements

With no nested stars, two occurrences of complement suffice and
are necessary. There is no bound on the number of disjoint stars
in the lower-bound statement. The example uses the binary alphabet,
requires even parity for the marked letter and compares the first
and last letters. The empty word is included. The lower bound still
holds after arbitrary changes on words with three consecutive marks.

Main results in the namespace ComplementBound:
* one_complement_iff
* needs_star
* robust
* complement_lower
* optimal_complement_count
-/

set_option autoImplicit false
open GSH GSH.PositiveForm

namespace ComplementBound

/-! ## Ordinary expressions -/

section

variable {A : Type} {n : Nat} {K L P X Q : Lang A}

/-- Expressions using only union, concatenation and star. -/
def Ordinary (n : Nat) (L : Lang A) : Prop :=
  ∃ e : Expr A, e.ComplementFree ∧ e.height ≤ n ∧ e.eval = L

namespace Ordinary

theorem empty : Ordinary n (fun _ : Word A => False) :=
  ⟨.empty, trivial, Nat.zero_le _, rfl⟩

theorem eps : Ordinary n (fun w : Word A => w = []) :=
  ⟨.eps, trivial, Nat.zero_le _, rfl⟩

theorem letter (a : A) : Ordinary n (fun w : Word A => w = [a]) :=
  ⟨.atom a, trivial, Nat.zero_le _, rfl⟩

theorem sum (h : Ordinary n K) (k : Ordinary n L) : Ordinary n (either K L) := by
  obtain ⟨e,e₀,e₁,rfl⟩ := h
  obtain ⟨f,f₀,f₁,rfl⟩ := k
  exact ⟨.sum e f,⟨e₀,f₀⟩,show max e.height f.height ≤ n by omega,rfl⟩

theorem cat (h : Ordinary n K) (k : Ordinary n L) : Ordinary n (join K L) := by
  obtain ⟨e,e₀,e₁,rfl⟩ := h
  obtain ⟨f,f₀,f₁,rfl⟩ := k
  exact ⟨.cat e f,⟨e₀,f₀⟩,show max e.height f.height ≤ n by omega,rfl⟩

theorem up (h : Ordinary n L) {m : Nat} (le : n ≤ m) : Ordinary m L := by
  obtain ⟨e,e₀,e₁,rfl⟩ := h
  exact ⟨e,e₀,Nat.le_trans e₁ le,rfl⟩

theorem star (h : Ordinary n L) : Ordinary (n+1) (Iter L) := by
  obtain ⟨e,e₀,e₁,rfl⟩ := h
  exact ⟨.star e,e₀,Nat.succ_le_succ e₁,rfl⟩

theorem word (u : Word A) : Ordinary n (fun w => w = u) := by
  induction u with
  | nil => exact eps
  | cons a u ih =>
    have h := (letter a).cat ih
    have eq : join (fun w => w = [a]) (fun w => w = u) = fun w => w = a :: u := by
      apply GSH.ext
      simp [join]
    exact eq ▸ h

theorem finite (D : List (Word A)) : Ordinary n (fun w => w ∈ D) := by
  induction D with
  | nil => simpa using (empty (n:=n) (A:=A))
  | cons d D ih => simpa [either] using (word d).sum ih

theorem bounded (ha : Listed A) (g : Nat) (b : ∀ w, L w → w.length ≤ g) : Ordinary n L := by
  classical
  obtain ⟨xs,hxs⟩ := ha
  let D := (boundedWords xs g).filter (fun w => decide (L w))
  have eq : (fun w => w ∈ D) = L := by
    apply GSH.ext
    intro w
    simp only [D,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨mem_boundedWords hxs (b _ h),h⟩⟩
  rw [← eq]
  exact finite D

theorem maxLength (pos : Ordinary 0 L) : ∃ g, ∀ w, L w → w.length ≤ g := by
  obtain ⟨e,h,g,rfl⟩ := pos
  induction e with
  | empty => exact ⟨0,fun _ hw => (show False from hw).elim⟩
  | eps => exact ⟨0,fun w hw => by rw [show w = [] from hw]; exact Nat.le_refl _⟩
  | atom a => exact ⟨1,fun w hw => by rw [show w = [a] from hw]; exact Nat.le_refl _⟩
  | compl => exact (show False from h).elim
  | star => simp [Expr.height] at g
  | sum e f ih jh =>
    simp only [Expr.height] at g
    change e.ComplementFree ∧ f.ComplementFree at h
    obtain ⟨a,ha⟩ := ih h.1 (by omega)
    obtain ⟨b,hb⟩ := jh h.2 (by omega)
    exact ⟨a+b,fun w hw => Or.elim hw
      (fun he => Nat.le_trans (ha _ he) (Nat.le_add_right ..))
      (fun hf => Nat.le_trans (hb _ hf) (Nat.le_add_left ..))⟩
  | cat e f ih jh =>
    simp only [Expr.height] at g
    change e.ComplementFree ∧ f.ComplementFree at h
    obtain ⟨a,ha⟩ := ih h.1 (by omega)
    obtain ⟨b,hb⟩ := jh h.2 (by omega)
    refine ⟨a+b,fun w hw => ?_⟩
    obtain ⟨u,v,hu,hv,rfl⟩ := hw
    rw [List.length_append]
    exact Nat.add_le_add (ha u hu) (hb v hv)

theorem full (ha : Listed A) : Ordinary 1 (fun _ : Word A => True) := by
  have e : Ordinary 0 (fun w : Word A => w.length = 1) :=
    bounded ha 1 fun _ hw => Nat.le_of_eq hw
  have eq : Iter (fun w : Word A => w.length = 1) = fun _ => True := by
    apply GSH.ext
    intro w
    refine ⟨fun _ => trivial,fun _ => ?_⟩
    induction w with
    | nil => exact .nil
    | cons a w ih => exact .cons (p:=[a]) rfl ih
  rw [← eq]
  exact e.star

theorem cofinite (ha : Listed A) (g : Nat) (b : ∀ w : Word A, g ≤ w.length → L w) :
    Ordinary 1 L := by
  have sm : Ordinary 1 (fun w : Word A => w.length ≤ g ∧ L w) :=
    bounded ha g fun _ hw => hw.1
  have ft : Ordinary 1 (fun w : Word A => w.length = g) :=
    bounded ha g fun _ hw => Nat.le_of_eq hw
  have eq : either (fun w : Word A => w.length ≤ g ∧ L w)
      (join (fun w => w.length = g) (fun _ => True)) = L := by
    apply GSH.ext
    intro w
    constructor
    · rintro (h|⟨u,v,h,_,rfl⟩)
      · exact h.2
      · apply b
        rw [List.length_append,h]
        omega
    · intro h
      by_cases hs : w.length ≤ g
      · exact .inl ⟨hs,h⟩
      · exact .inr ⟨w.take g,w.drop g,by simp only [List.length_take]; omega,trivial,
          (List.take_append_drop _ _).symm⟩
  rw [← eq]
  exact sm.sum (ft.cat (full ha))

end Ordinary

end

/-! ## One complement outside stars -/

section

variable {A : Type} {n : Nat} {K L P X Q : Lang A}

/-- A single complement surrounded by ordinary expressions. -/
def Form (n : Nat) (L : Lang A) : Prop :=
  ∃ F P H Q : Lang A,
    Ordinary n F ∧ Ordinary n P ∧ Ordinary n H ∧ Ordinary n Q ∧
      L = either F (join P (join (neg H) Q))

private theorem assoc (X Y Z : Lang A) : join (join X Y) Z = join X (join Y Z) := by
  apply GSH.ext
  intro w
  constructor
  · rintro ⟨_,z,⟨a,b,ha,hb,rfl⟩,hz,rfl⟩
    exact ⟨a,b++z,ha,⟨b,z,hb,hz,rfl⟩,List.append_assoc ..⟩
  · rintro ⟨a,_,ha,⟨b,z,hb,hz,rfl⟩,rfl⟩
    exact ⟨a++b,z,⟨a,b,ha,hb,rfl⟩,hz,(List.append_assoc ..).symm⟩

private theorem distL (X Y Z : Lang A) :
    join X (either Y Z) = either (join X Y) (join X Z) := by
  apply GSH.ext
  intro w
  unfold join either
  simp only [or_and_right,and_or_left,exists_or]

private theorem distR (X Y Z : Lang A) :
    join (either X Y) Z = either (join X Z) (join Y Z) := by
  apply GSH.ext
  intro w
  unfold either join
  simp only [or_and_right,exists_or]

theorem Ordinary.form (pos : Ordinary n L) : Form n L := by
  refine ⟨_,_,_,_,pos,.empty,.empty,.empty,?_⟩
  apply GSH.ext
  simp [join,either]

theorem Ordinary.flip (pos : Ordinary n L) : Form n (neg L) := by
  refine ⟨_,_,_,_,.empty,.eps,pos,.eps,?_⟩
  apply GSH.ext
  simp [join,either]

namespace Form

theorem sumR (f : Form n K) (p : Ordinary n L) : Form n (either K L) := by
  obtain ⟨F,U,H,V,h,a,b,c,rfl⟩ := f
  refine ⟨_,_,_,_,h.sum p,a,b,c,?_⟩
  apply GSH.ext
  intro w
  change (F w ∨ _) ∨ L w ↔ (F w ∨ L w) ∨ _
  exact or_assoc.trans ((or_congr Iff.rfl or_comm).trans or_assoc.symm)

theorem sumL (p : Ordinary n K) (f : Form n L) : Form n (either K L) := by
  obtain ⟨F,U,H,V,h,a,b,c,rfl⟩ := f
  exact ⟨_,_,_,_,p.sum h,a,b,c,GSH.ext fun _ => or_assoc.symm⟩

theorem catR (f : Form n K) (p : Ordinary n L) : Form n (join K L) := by
  obtain ⟨F,U,H,V,h,a,b,c,rfl⟩ := f
  exact ⟨_,_,_,_,h.cat p,a,b,c.cat p,by rw [distR,assoc U,assoc (neg H)]⟩

theorem catL (p : Ordinary n K) (f : Form n L) : Form n (join K L) := by
  obtain ⟨F,U,H,V,h,a,b,c,rfl⟩ := f
  exact ⟨_,_,_,_,p.cat h,p.cat a,b,c,by rw [distL,assoc K U]⟩

theorem up (f : Form n L) {m : Nat} (le : n ≤ m) : Form m L := by
  obtain ⟨F,U,H,V,h,a,b,c,rfl⟩ := f
  exact ⟨_,_,_,_,h.up le,a.up le,b.up le,c.up le,rfl⟩

end Form

end

/-! ## Eliminating a complement under a star -/

section

variable {A : Type} {n : Nat} {K L P X Q : Lang A}

private def core (L P Q : Lang A) : Lang A :=
  fun z => ∀ p q, P p → Q q → Iter L (p ++ z ++ q)

private theorem step {d : Word A} (h : L d) : Iter L d := by
  simpa using (Iter.cons h (Iter.nil (L:=L)))

private theorem inside {F H : Lang A} (eq : L = either F (join P (join (neg H) Q)))
    {z : Word A} (h : ¬ H z) : core L P Q z := by
  intro p q hp hq
  apply step
  rw [eq,List.append_assoc]
  exact .inr ⟨p,z++q,hp,⟨z,q,h,hq,rfl⟩,rfl⟩

private theorem split {F H : Lang A} (eq : L = either F (join P (join (neg H) Q)))
    {w : Word A} (hw : Iter L w) :
    Iter F w ∨ ∃ x p z q y, Iter F x ∧ P p ∧ core L P Q z ∧ Q q ∧ Iter F y ∧
      w = x ++ p ++ z ++ q ++ y := by
  have sub {u} (hu : Iter F u) : Iter L u := by
    rw [eq]
    exact Iter.mono (fun _ h => Or.inl h) hu
  induction hw with
  | nil => exact Or.inl .nil
  | @cons d w hd _ ih =>
    rw [eq] at hd
    rcases hd with hd | ⟨p,_,hp,⟨z,q,hz,hq,rfl⟩,rfl⟩
    · rcases ih with h | ⟨x,p,z,q,y,hx,hp,hz,hq,hy,rfl⟩
      · exact Or.inl (.cons hd h)
      · exact Or.inr ⟨d++x,p,z,q,y,.cons hd hx,hp,hz,hq,hy,by simp [List.append_assoc]⟩
    · have hz' := inside eq hz
      rcases ih with h | ⟨x,u,m,v,y,hx,hu,hm,hv,hy,rfl⟩
      · exact Or.inr ⟨[],p,z,q,w,.nil,hp,hz',hq,h,by simp [List.append_assoc]⟩
      · refine Or.inr ⟨[],p,z++q++x++u++m,v,y,.nil,hp,?_,hv,hy,by simp [List.append_assoc]⟩
        intro a b ha hb
        simpa only [List.append_assoc] using
          ((hz' a q ha hq).append (sub hx)).append (hm u b hu hb)

/-- When the sole complement is under a star, it can be eliminated.
The first and last uses of the complemented branch enclose a cofinite language. -/
theorem Form.positive_star (ha : Listed A) (f : Form 0 L) : Ordinary 1 (Iter L) := by
  obtain ⟨F,P,H,Q,h,a,b,c,eq⟩ := f
  have dense : Ordinary 1 (core L P Q) := by
    obtain ⟨g,bound⟩ := b.maxLength
    apply Ordinary.cofinite ha (g+1)
    exact fun w m => inside eq fun hw => by have := bound w hw; omega
  have pos := h.star.sum
    (h.star.cat ((a.up (show 0 ≤ 1 by decide)).cat (dense.cat ((c.up (Nat.zero_le 1)).cat h.star))))
  have sub {u} (hu : Iter F u) : Iter L u := by
    rw [eq]
    exact Iter.mono (fun _ e => Or.inl e) hu
  have same : Iter L =
      either (Iter F) (join (Iter F) (join P (join (core L P Q) (join Q (Iter F))))) := by
    apply GSH.ext
    intro w
    constructor
    · intro hw
      rcases split eq hw with direct | ⟨x,p,z,q,y,hx,hp,hz,hq,hy,rfl⟩
      · exact .inl direct
      · exact .inr ⟨x,_,hx,⟨p,_,hp,⟨z,_,hz,⟨q,y,hq,hy,rfl⟩,rfl⟩,rfl⟩,
          by simp [List.append_assoc]⟩
    · rintro (direct | ⟨x,_,hx,⟨p,_,hp,⟨z,_,hz,⟨q,y,hq,hy,rfl⟩,rfl⟩,rfl⟩,rfl⟩)
      · exact sub direct
      · simpa only [List.append_assoc] using ((sub hx).append (hz p q hp hq)).append (sub hy)
  rw [same]
  exact pos

end

/-! ## Characterization -/

section

variable {A : Type} {n : Nat} {K L P X Q : Lang A}

theorem no_complements (e : Expr A) (h : e.complementCount = 0) : e.ComplementFree := by
  induction e with
  | empty | eps | atom => trivial
  | sum x y ih jh | cat x y ih jh =>
    simp only [Expr.complementCount] at h
    exact ⟨ih (by omega),jh (by omega)⟩
  | compl => simp [Expr.complementCount] at h
  | star _ ih => exact ih h

private theorem flat (ha : Listed A) (e : Expr A) (hn : n ≤ 1) (small : e.height ≤ n)
    (one : e.complementCount ≤ 1) : Form n e.eval := by
  induction e generalizing n with
  | empty => exact Ordinary.empty.form
  | eps => exact Ordinary.eps.form
  | atom a => exact (Ordinary.letter a).form
  | compl e _ =>
    simp only [Expr.complementCount] at one
    exact Ordinary.flip ⟨e,no_complements e (by omega),small,rfl⟩
  | star e ih =>
    simp only [Expr.height] at small
    have form := ih (n:=0) (by omega) (by omega) one
    have hn' : n = 1 := by omega
    subst n
    exact (form.positive_star ha).form
  | sum e f ih jh =>
    simp only [Expr.height] at small
    simp only [Expr.complementCount] at one
    by_cases zero : f.complementCount = 0
    · exact (ih hn (by omega) (by omega)).sumR ⟨f,no_complements f zero,by omega,rfl⟩
    · exact Form.sumL ⟨e,no_complements e (by omega),by omega,rfl⟩ (jh hn (by omega) (by omega))
  | cat e f ih jh =>
    simp only [Expr.height] at small
    simp only [Expr.complementCount] at one
    by_cases zero : f.complementCount = 0
    · exact (ih hn (by omega) (by omega)).catR ⟨f,no_complements f zero,by omega,rfl⟩
    · exact Form.catL ⟨e,no_complements e (by omega),by omega,rfl⟩ (jh hn (by omega) (by omega))

/-- A structural description of expressions with at most one complement
and no nested stars. The number of disjoint star occurrences is unrestricted. -/
theorem one_complement_iff (ha : Listed A) (L : Lang A) :
    (∃ e : Expr A, e.eval = L ∧ e.height ≤ 1 ∧ e.complementCount ≤ 1) ↔ Form 1 L := by
  constructor
  · rintro ⟨e,rfl,h,k⟩
    exact flat ha e (Nat.le_refl 1) h k
  · rintro ⟨F,P,H,Q,⟨f,hf,nf,rfl⟩,⟨p,hp,np,rfl⟩,⟨d,hd,nd,rfl⟩,⟨q,hq,nq,rfl⟩,rfl⟩
    have zero (e : Expr A) (a : e.ComplementFree) : e.complementCount = 0 := by
      induction e with
      | empty | eps | atom => rfl
      | compl => exact (show False from a).elim
      | star _ ih => exact ih a
      | sum x y ih jh | cat x y ih jh =>
        change x.ComplementFree ∧ y.ComplementFree at a
        simp [Expr.complementCount,ih a.1,jh a.2]
    refine ⟨.sum f (.cat p (.cat (.compl d) q)),rfl,?_,?_⟩
    · simp only [Expr.height]
      omega
    · simp [Expr.complementCount,zero f hf,zero p hp,zero d hd,zero q hq]

end

/-! ## Sparse deletion with control of endpoints -/

section

def sameEnds (w : Word Bool) : Prop := evenMarked w ∧ w.head? = w.getLast?

/-! ## Framing a sparse word -/

variable {g n : Nat} {w : Word Bool}

theorem sparse_reverse (h : Sparse g w) : Sparse g w.reverse := by
  intro p u q eq short
  have r : w = q.reverse ++ u.reverse ++ p.reverse := by
    simpa only [List.reverse_reverse, List.reverse_append, List.append_assoc]
      using congrArg List.reverse eq
  simpa using h _ _ _ r (by simpa using short)

/-- A short leading block inside a long run of false has no marks. -/
private theorem clear_prefix {x y z : Word Bool}
    (eq : x ++ y = List.replicate n false ++ z) (le : x.length ≤ n) :
    x.count true = 0 := by
  have k : x.length ≤ (List.replicate n false).length := by simpa using le
  have cut := congrArg (List.take x.length) eq
  rw [List.take_left, List.take_append_of_le_length k, List.take_replicate] at cut
  rw [cut]
  simp [List.count_replicate]

private theorem sparse_cons (h : Sparse g w) (c : Bool)
    (clear : c = true → ∃ z, w = List.replicate g false ++ z) : Sparse g (c :: w) := by
  intro p u q eq short
  cases p with
  | cons a p =>
    simp only [List.cons_append, List.cons.injEq] at eq
    exact h p u q eq.2 short
  | nil =>
    cases u with
    | nil => simp
    | cons a v =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      simp only [List.length_cons] at short
      cases c with
      | false => simpa using h [] v q rfl (by omega)
      | true =>
        obtain ⟨z, hz⟩ := clear rfl
        simp [clear_prefix hz (by omega)]

def edge (g : Nat) (c : Bool) := c :: List.replicate g false

private def frame (g : Nat) (c : Bool) (u : Word Bool) :=
  edge g c ++ u ++ (edge g c).reverse

theorem sparse_edge (h : Sparse g w) (c : Bool) : Sparse g (edge g c ++ w) := by
  have pad (m : Nat) : Sparse g (List.replicate m false ++ w) := by
    induction m with
    | zero => exact h
    | succ m ih =>
      rw [List.replicate_succ, List.cons_append]
      exact sparse_cons ih false (by simp)
  exact sparse_cons (pad g) c (fun _ => ⟨w, rfl⟩)

private theorem sparse_frame (h : Sparse g w) (c : Bool) : Sparse g (frame g c w) := by
  simpa [frame] using sparse_reverse (sparse_edge (sparse_reverse (sparse_edge h c)) c)

private theorem frame_count (g : Nat) (c : Bool) (w : Word Bool) :
    (frame g c w).count true = w.count true + if c then 2 else 0 := by
  cases c <;> simp [frame, edge, List.count_replicate] <;> omega

theorem hard_fiber (g : Nat) (c : Bool) :
    ∃ w : Word Bool, sameEnds w ∧ w.head? = some c ∧ w.getLast? = some c ∧
      Sparse g w ∧ g < w.count true := by
  obtain ⟨u, sp, count⟩ := Sparse.many g (2*(g+1))
  have first : (frame g c u).head? = some c := rfl
  have last : (frame g c u).getLast? = some c := by
    rw [frame, List.getLast?_append, List.getLast?_reverse]
    rfl
  refine ⟨frame g c u, ⟨?_, first.trans last.symm⟩, first, last, sparse_frame sp c, ?_⟩
  · unfold evenMarked
    rw [frame_count, count]
    split <;> omega
  · rw [frame_count, count]
    omega

/-! ## Controlling a deletion -/

/-- A factor crossing the join can be tested before deletion
by putting back the removed block. -/
theorem sparse_delete {p u q : Word Bool}
    (h : Sparse n (p ++ u ++ q)) (le : g + u.length ≤ n) : Sparse g (p ++ q) := by
  intro a v b eq short
  rw [List.append_assoc a] at eq
  rcases List.append_eq_append_iff.mp eq with ⟨r, _, eq⟩ | ⟨r, eq, sep⟩
  · exact h (p ++ u ++ r) v b (by rw [eq]; simp [List.append_assoc]) (by omega)
  · rcases List.append_eq_append_iff.mp sep with ⟨s, cut, _⟩ | ⟨s, cut, endq⟩
    · exact h a v (s ++ u ++ q) (by rw [eq, cut]; simp [List.append_assoc]) (by omega)
    · rw [eq, endq] at h
      rw [cut, List.length_append] at short
      have bound : (r ++ u ++ s).length ≤ n := by
        simp only [List.length_append]
        omega
      have low := h a _ b (by simp [List.append_assoc]) bound
      rw [cut]
      simp only [List.count_append] at low ⊢
      omega

private theorem keep_head {p u q : Word Bool}
    (eq : frame n false w = p ++ u ++ q) (le : u.length ≤ n) (hit : 0 < u.count true) :
    (p ++ q).head? = some false := by
  cases p with
  | nil =>
    rw [List.nil_append, frame, List.append_assoc] at eq
    have clear := clear_prefix (n:=n+1) eq.symm (by omega)
    omega
  | cons a p =>
    exact (congrArg List.head? eq).symm

private theorem keep_ends {p u q : Word Bool}
    (eq : frame n false w = p ++ u ++ q) (le : u.length ≤ n) (hit : 0 < u.count true) :
    (p ++ q).head? = (p ++ q).getLast? := by
  have rev : frame n false w.reverse = q.reverse ++ u.reverse ++ p.reverse := by
    simpa [frame, List.append_assoc] using congrArg List.reverse eq
  rw [keep_head eq le hit, ← List.head?_reverse, List.reverse_append]
  exact (keep_head rev (by simpa using le) (by simpa using hit)).symm

/-! ## Finding a short marked factor

This strengthens the deletion argument of GSH.PositiveForm.Sparse by
exhibiting the deleted factor. Sparsity is needed only when applying
the result, since for now we need only a positive number of marks.
-/

private theorem finite_length (e : Expr Bool) (pos : e.ComplementFree)
    (h : e.height = 0) {w : Word Bool} (hw : e.eval w) : w.length ≤ letters e := by
  induction e generalizing w with
  | empty => exact (show False from hw).elim
  | eps => rw [show w = [] from hw]; exact Nat.le_refl _
  | atom a => rw [show w = [a] from hw]; exact Nat.le_refl _
  | compl _ _ => exact (show False from pos).elim
  | star a _ => simp [Expr.height] at h
  | sum e f le lf =>
    simp only [Expr.height] at h
    change e.ComplementFree ∧ f.ComplementFree at pos
    rw [letters]
    rcases hw with h | h
    · exact Nat.le_trans (le pos.1 (by omega) h) (Nat.le_add_right _ _)
    · exact Nat.le_trans (lf pos.2 (by omega) h) (Nat.le_add_left _ _)
  | cat e f le lf =>
    simp only [Expr.height] at h
    change e.ComplementFree ∧ f.ComplementFree at pos
    obtain ⟨u,v,hu,hv,rfl⟩ := hw
    rw [letters,List.length_append]
    exact Nat.add_le_add (le pos.1 (by omega) hu) (lf pos.2 (by omega) hv)

private theorem cut_factor {L : Lang Bool} {m : Nat}
    (bound : ∀ u, L u → u.length ≤ m) (hw : Iter L w) (marked : 0 < w.count true) :
    ∃ p u q, w = p ++ u ++ q ∧ u.length ≤ m ∧ 0 < u.count true ∧ Iter L (p ++ q) := by
  induction hw with
  | nil => simp at marked
  | @cons s w hs hw ih =>
    by_cases hit : 0 < s.count true
    · exact ⟨[], s, w, rfl, bound s hs, hit, hw⟩
    rw [List.count_append] at marked
    obtain ⟨p, u, q, rfl, le, mark, rest⟩ := ih (by omega)
    refine ⟨s ++ p, u, q, by simp [List.append_assoc], le, mark, ?_⟩
    rw [List.append_assoc]
    exact .cons hs rest

private theorem deletable (e : Expr Bool) (pos : e.ComplementFree) (h : e.height ≤ 1)
    (hw : e.eval w) (large : letters e < w.count true) :
    ∃ p u q, w = p ++ u ++ q ∧ u.length ≤ letters e ∧
      0 < u.count true ∧ e.eval (p ++ q) := by
  induction e generalizing w with
  | empty => exact (show False from hw).elim
  | eps => simp [letters, show w = [] from hw] at large
  | atom a =>
    have lt : w.length < w.count true := by
      rw [show w = [a] from hw] at large ⊢
      exact large
    exact (Nat.not_lt_of_ge List.count_le_length lt).elim
  | compl _ _ => exact (show False from pos).elim
  | star e _ =>
    simp only [Expr.height] at h
    exact cut_factor (L:=e.eval)
      (fun _ he => finite_length e pos (by omega) he) hw (Nat.zero_lt_of_lt large)
  | sum e f le lf =>
    simp only [Expr.height] at h
    change e.ComplementFree ∧ f.ComplementFree at pos
    rw [letters] at large ⊢
    rcases hw with he | hf
    · obtain ⟨p, u, q, eq, len, hit, rest⟩ := le pos.1 (by omega) he (by omega)
      exact ⟨p, u, q, eq, by omega, hit, Or.inl rest⟩
    · obtain ⟨p, u, q, eq, len, hit, rest⟩ := lf pos.2 (by omega) hf (by omega)
      exact ⟨p, u, q, eq, by omega, hit, Or.inr rest⟩
  | cat e f le lf =>
    simp only [Expr.height] at h
    change e.ComplementFree ∧ f.ComplementFree at pos
    rw [letters] at large ⊢
    obtain ⟨x, y, hx, hy, rfl⟩ := hw
    rw [List.count_append] at large
    by_cases many : letters e < x.count true
    · obtain ⟨p, u, q, rfl, len, hit, rest⟩ := le pos.1 (by omega) hx many
      exact ⟨p, u, q ++ y, by simp [List.append_assoc], by omega, hit,
        p ++ q, y, rest, hy, by simp [List.append_assoc]⟩
    · obtain ⟨p, u, q, rfl, len, hit, rest⟩ := lf pos.2 (by omega) hy (by omega)
      exact ⟨x ++ p, u, q, by simp [List.append_assoc], by omega, hit,
        x, p ++ q, hx, rest, by simp [List.append_assoc]⟩

/-- Three consecutive marked letters. -/
def Triple (w : Word Bool) : Prop :=
  ∃ x y : Word Bool, w = x ++ [true,true,true] ++ y

private theorem no_adjacent {w : Word Bool} (h : Sparse 2 w) (x y : Word Bool) :
    w ≠ x ++ [true,true] ++ y := fun eq =>
  (by decide : ¬ [true,true].count true ≤ 1) (h x [true,true] y eq (by decide))

/-- At least one of the two adjacent pairs in a triple lies entirely
on one side of the cut. -/
theorem sparse_append_no_triple {u v : Word Bool} (hu : Sparse 2 u) (hv : Sparse 2 v) :
    ¬ Triple (u ++ v) := by
  rintro ⟨x,y,eq⟩
  have split : u ++ v = (x ++ [true]) ++ (true :: true :: y) := by
    rw [eq]
    simp [List.append_assoc]
  rcases List.append_eq_append_iff.mp split with ⟨r,_,back⟩ | ⟨r,front,back⟩
  · exact no_adjacent hv r y (by rw [back,List.append_assoc]; rfl)
  · cases r with
    | nil => exact no_adjacent hv [] y back.symm
    | cons a r =>
      have ha : a = true := (List.cons.inj back).1.symm
      exact no_adjacent hu x r (by rw [front,ha]; simp [List.append_assoc])

private theorem sparse_no_triple {w : Word Bool} (h : Sparse 2 w) : ¬ Triple w := by
  rintro ⟨x,y,eq⟩
  exact no_adjacent h x (true::y) (by rw [eq]; simp [List.append_assoc])

/-- The sublanguage condition is needed only away from triples.
The two remaining parts after a deletion are each sparse. -/
private theorem low_exclusion {e : Expr Bool} (pos : e.ComplementFree) (ht : e.height ≤ 1)
    (sub : ∀ w, ¬ Triple w → e.eval w → sameEnds w) {w : Word Bool}
    (sp : Sparse 2 w) (hs : Sparse (letters e) w) (large : letters e < w.count true) :
    ¬ e.eval w := by
  intro ok
  have old := (sub w (sparse_no_triple sp) ok).1
  obtain ⟨p,u,q,rfl,len,hit,rest⟩ := deletable e pos ht ok large
  have new := (sub _ (sparse_append_no_triple sp.left.left sp.right) rest).1
  have small := hs p u q rfl len
  unfold evenMarked at old new
  simp only [List.count_append] at old new
  omega

private theorem odd_delete_low (e : Expr Bool) (pos : e.ComplementFree) (h : e.height ≤ 1)
    (odd : ∀ w : Word Bool, Sparse 2 w → ¬ evenMarked w → e.eval w) (g : Nat) :
    ∃ v : Word Bool, sameEnds v ∧ Sparse g v ∧ g < v.count true ∧ e.eval v := by
  let n := g + letters e + 2
  obtain ⟨w, sp, many⟩ := Sparse.many n (2*n+1)
  have count : (frame n false w).count true = 2*n+1 := by
    simp [frame_count, many]
  have safe := sparse_frame sp false
  have accepted := odd _ (safe.shrink (by omega)) (by unfold evenMarked; omega)
  obtain ⟨p, u, q, eq, len, hit, rest⟩ := deletable e pos h accepted (by omega)
  rw [eq] at safe count
  have atMostOne := safe p u q rfl (by omega)
  have after : (p ++ q).count true = 2*n := by
    simp only [List.count_append] at count ⊢
    omega
  exact ⟨p ++ q, ⟨by unfold evenMarked; omega, keep_ends eq (by omega) hit⟩,
    sparse_delete safe (by omega), by omega, rest⟩

/-- If an ordinary height-one expression accepts every odd word, it
also accepts even words with equal endpoints and arbitrarily many
well-separated marked letters. -/
theorem odd_delete (e : Expr Bool) (pos : e.ComplementFree) (h : e.height ≤ 1)
    (odd : ∀ w : Word Bool, ¬ evenMarked w → e.eval w) (g : Nat) :
    ∃ v : Word Bool, sameEnds v ∧ Sparse g v ∧ g < v.count true ∧ e.eval v :=
  odd_delete_low e pos h (fun w _ => odd w) g

end

/-! ## A binary regular language -/

section

private theorem first (c : Bool) : AtMost 0 (fun w : Word Bool => w.head? = some c) := by
  have top : AtMost 0 (fun _ : Word Bool => True) := by
    exact ⟨.compl .empty,Nat.le_refl 0,GSH.ext fun w => by simp [Expr.eval,neg]⟩
  have h := (AtMost.singleton [c]).cat top
  have eq : join (fun w => w = [c]) (fun _ : Word Bool => True) = fun w => w.head? = some c := by
    apply GSH.ext
    simp [join,List.head?_eq_some_iff]
  exact eq ▸ h

private theorem last (c : Bool) : AtMost 0 (fun w : Word Bool => w.getLast? = some c) := by
  have top : AtMost 0 (fun _ : Word Bool => True) := by
    exact ⟨.compl .empty,Nat.le_refl 0,GSH.ext fun w => by simp [Expr.eval,neg]⟩
  have h := top.cat (AtMost.singleton [c])
  have eq : join (fun _ : Word Bool => True) (fun w => w = [c]) = fun w => w.getLast? = some c := by
    apply GSH.ext
    simp [join,List.getLast?_eq_some_iff]
  exact eq ▸ h

theorem sameEnds_regular : Regular sameEnds := by
  have ends : AtMost 0 (fun w : Word Bool => w.head? = w.getLast?) := by
    have h := (AtMost.singleton ([] : Word Bool)).sum
      (((first false).inter (last false)).sum ((first true).inter (last true)))
    have eq : (fun w : Word Bool => w.head? = w.getLast?) =
        either (fun w => w = [])
          (either (both (fun w => w.head? = some false) (fun w => w.getLast? = some false))
            (both (fun w => w.head? = some true) (fun w => w.getLast? = some true))) := by
      apply GSH.ext
      intro w
      simp only [both,either]
      constructor
      · intro e
        cases h : w.head? with
        | none => exact .inl (List.head?_eq_none_iff.mp h)
        | some a =>
          rw [← e,h]
          cases a <;> simp
      · rintro (rfl | ⟨x,y⟩ | ⟨x,y⟩)
        · rfl
        · exact x.trans y.symm
        · exact x.trans y.symm
    rw [eq]
    exact h
  obtain ⟨e,_,height,eq⟩ := ordinary_two.1
  have even : AtMost 2 evenMarked := ⟨e,Nat.le_of_eq height,eq⟩
  exact regular_of_bound (even.inter (ends.up (Nat.zero_le 2)))

theorem head_keep {x y : Word Bool} (h : x ≠ []) : (x++y).head? = x.head? := by
  cases x with
  | nil => contradiction
  | cons => rfl

theorem tail_keep {x y : Word Bool} (h : y ≠ []) : (x++y).getLast? = y.getLast? := by
  rw [List.getLast?_append]
  cases e : y.getLast? with
  | none => exact (h (List.getLast?_eq_none_iff.mp e)).elim
  | some => rfl

theorem sparse_exclusion {e : Expr Bool} (pos : e.ComplementFree) (ht : e.height ≤ 1)
    (sub : ∀ w, e.eval w → sameEnds w) {w : Word Bool}
    (hs : Sparse (letters e) w) (large : letters e < w.count true) : ¬ e.eval w := by
  intro ok
  obtain ⟨z,hz,k⟩ := lower_count e pos ht ok hs large
  have old := (sub w ok).1
  have new := (sub z hz).1
  unfold evenMarked at old new
  omega

end

/-! ## Sharpness -/

section

/-- It suffices to know the language away from triples. In a
one-complement form the only 2-sparse word in either exterior
language would be the empty word. -/
private theorem no_low_form (L : Lang Bool)
    (matchLow : ∀ w, ¬ Triple w → (L w ↔ sameEnds w)) : ¬ Form 1 L := by
  rintro ⟨_,_,_,_,⟨f,pf,hf,rfl⟩,⟨p,pp,hp,rfl⟩,⟨d,pd,hd,rfl⟩,⟨q,pq,hq,rfl⟩,eq⟩
  have fsub (w) (low : ¬ Triple w) (hw : f.eval w) : sameEnds w := by
    apply (matchLow w low).mp
    rw [eq]
    exact .inl hw
  have prod (u z v) (hu : p.eval u) (hz : ¬ d.eval z) (hv : q.eval v) :
      L (u++z++v) := by
    rw [eq]
    exact .inr ⟨u,_,hu,⟨z,v,hz,hv,rfl⟩,List.append_assoc ..⟩
  have both_ends (c : Bool) : ∃ u z v, p.eval u ∧ ¬ d.eval z ∧ q.eval v ∧
      (u++z).head? = some c ∧ (z++v).getLast? = some c ∧
      Sparse 2 (u++z) ∧ Sparse 2 (z++v) := by
    obtain ⟨w,yes,front,back,sp,many⟩ := hard_fiber (2+letters f+letters p+letters q) c
    have two : Sparse 2 w := sp.shrink (by omega)
    have noF := low_exclusion pf hf fsub two (sp.shrink (by omega)) (by omega)
    have good := (matchLow w (sparse_no_triple two)).mpr yes
    rw [eq] at good
    obtain ⟨u,_,hu,⟨z,v,hz,hv,rfl⟩,rfl⟩ := Or.resolve_left good noF
    have right : z++v ≠ [] := by
      intro nil
      have sub (a) (low : ¬ Triple a) (ha : p.eval a) : sameEnds a := by
        apply (matchLow a low).mp
        have h := prod a z v ha hz hv
        rwa [List.append_assoc,nil,List.append_nil] at h
      rw [nil,List.append_nil] at sp many two
      exact low_exclusion pp hp sub two (sp.shrink (by omega)) (by omega) hu
    have left : u++z ≠ [] := by
      intro nil
      have sub (a) (low : ¬ Triple a) (ha : q.eval a) : sameEnds a := by
        apply (matchLow a low).mp
        have h := prod u z a hu hz ha
        rwa [nil,List.nil_append] at h
      rw [← List.append_assoc,nil,List.nil_append] at sp many two
      exact low_exclusion pq hq sub two (sp.shrink (by omega)) (by omega) hv
    rw [← List.append_assoc,head_keep left] at front
    rw [tail_keep right] at back
    refine ⟨u,z,v,hu,hz,hv,front,back,?_,two.right⟩
    rw [← List.append_assoc] at two
    exact two.left
  have pre (u) (hu : p.eval u) (sp : Sparse 2 u) : u = [] := by
    cases he : u.head? with
    | none => exact List.head?_eq_none_iff.mp he
    | some b =>
      obtain ⟨_,z,v,_,hz,hv,_,last,_,sv⟩ := both_ends (!b)
      have good := prod u z v hu hz hv
      rw [List.append_assoc] at good
      have collision := ((matchLow _ (sparse_append_no_triple sp sv)).mp good).2
      have ne : z++v ≠ [] := by intro h; simp [h] at last
      rw [tail_keep ne,last,List.head?_append,he] at collision
      cases b <;> simp [Option.or] at collision
  have post (v) (hv : q.eval v) (sp : Sparse 2 v) : v = [] := by
    cases he : v.getLast? with
    | none => exact List.getLast?_eq_none_iff.mp he
    | some b =>
      obtain ⟨u,z,_,hu,hz,_,first,_,su,_⟩ := both_ends (!b)
      have collision := ((matchLow _ (sparse_append_no_triple su sp)).mp (prod u z v hu hz hv)).2
      have ne : u++z ≠ [] := by intro h; simp [h] at first
      rw [head_keep ne,first,List.getLast?_append,he] at collision
      cases b <;> simp [Option.or] at collision
  have odd (w) (sp : Sparse 2 w) (h : ¬ evenMarked w) : d.eval w := by
    obtain ⟨u,_,v,hu,_,hv,_,_,su,sv⟩ := both_ends false
    apply Classical.byContradiction
    intro miss
    have yes := prod u w v hu miss hv
    rw [pre u hu su.left,post v hv sv.right,List.nil_append,List.append_nil] at yes
    exact h ((matchLow w (sparse_no_triple sp)).mp yes).1
  obtain ⟨w,yes,sp,many,inside⟩ := odd_delete_low d pd hd odd (letters f+2)
  have two : Sparse 2 w := sp.shrink (by omega)
  have noF := low_exclusion pf hf fsub two (sp.shrink (by omega)) (by omega)
  have good := (matchLow w (sparse_no_triple two)).mpr yes
  rw [eq] at good
  obtain ⟨u,_,hu,⟨z,v,hz,hv,rfl⟩,rfl⟩ := Or.resolve_left good noF
  rw [pre u hu two.left,post v hv two.right.right,List.nil_append,List.append_nil] at inside
  exact hz inside

/-- Changing the language on words containing three consecutive marks
does not affect the two-complement lower bound. -/
theorem robust (L : Lang Bool) (matchLow : ∀ w, ¬ Triple w → (L w ↔ sameEnds w))
    (e : Expr Bool) (ht : e.height ≤ 1) (val : e.eval = L) : 2 ≤ e.complementCount := by
  apply Nat.le_of_not_gt
  intro small
  apply no_low_form L matchLow
  exact (one_complement_iff ⟨[false,true],by intro a; cases a <;> simp⟩ _).mp
    ⟨e,val,ht,by omega⟩

theorem no_form : ¬ Form 1 sameEnds :=
  no_low_form sameEnds (fun _ _ => Iff.rfl)

theorem needs_star : ¬ AtMost 0 sameEnds := by
  intro h
  obtain ⟨n,stable⟩ := starFree_stable true h
  have eq := stable (2*n) (2*n+1) (by omega) (by omega)
  simp only [sameEnds,evenMarked,List.count_replicate_self,List.head?_replicate,
    List.getLast?_replicate,and_true] at eq
  omega

theorem complement_lower (e : Expr Bool) (h : e.height ≤ 1) (value : e.eval = sameEnds) :
    2 ≤ e.complementCount :=
  robust sameEnds (fun _ _ => Iff.rfl) e h value

/-- Two complements are necessary and sufficient for a universal
bound at generalized star height one, even on two letters. -/
theorem optimal_complement_count (m : Nat) :
    (∀ {A : Type}, Listed A → ∀ L : Lang A, Regular L →
        ∃ e : Expr A, e.eval = L ∧ e.height ≤ 1 ∧ e.complementCount ≤ m) ↔ 2 ≤ m := by
  constructor
  · intro h
    obtain ⟨e,value,ht,ct⟩ :=
      h (A:=Bool) ⟨[false,true],by intro a; cases a <;> simp⟩ _ sameEnds_regular
    exact Nat.le_trans (complement_lower e ht value) ct
  · intro h A ha L reg
    obtain ⟨e,value,ht,_,ct,_⟩ := two_stars ha L reg
    exact ⟨e,value,Nat.le_of_eq ht,by omega⟩

end

#print sameEnds
#check one_complement_iff
#check sameEnds_regular
#check needs_star
#check robust
#check complement_lower
#check optimal_complement_count
#print axioms one_complement_iff
#print axioms needs_star
#print axioms robust
#print axioms complement_lower
#print axioms optimal_complement_count

end ComplementBound
