import GSH.PositiveForm.Occurrences

/-!
# One residual test gives exactly one positive side

For a finite input alphabet, any test of membership of
u ++ w.map f ++ v in the star of a finite language is a single side.
The output alphabet can be infinite, and f need not be injective.
Only the two short outer pieces of the mapped word depend on the
contexts. All tests with the same f and G can use the same dictionary.
-/

set_option autoImplicit false
namespace Residual
open GSH GSH.PositiveForm

variable {A B : Type}

/-- The bound does not require the ambient alphabet to be finite. -/
private theorem bounded (G : List (Word B)) :
    ∃ n, ∀ d ∈ G, d.length ≤ n := by
  induction G with
  | nil => exact ⟨0, by simp⟩
  | cons d G ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨max d.length n, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (h x hx) (Nat.le_max_right _ _)

/-- List the words of length at most n satisfying an arbitrary predicate. -/
private theorem finitePart (ha : Listed A) (n : Nat) (L : Lang A) :
    ∃ T : List (Word A), ∀ w, w ∈ T ↔ w.length ≤ n ∧ L w := by
  classical
  obtain ⟨xs,hxs⟩ := ha
  refine ⟨(boundedWords xs n).filter (fun w => decide (w.length ≤ n ∧ L w)), ?_⟩
  intro w
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨mem_boundedWords hxs h.1,h⟩⟩

private abbrev star (G : List (Word B)) : Lang B := Iter (fun d => d ∈ G)

/-- A factorization has a cut within n letters to the right of any gap. -/
private theorem cut {G : List (Word B)} {n : Nat} (bound : ∀ d ∈ G, d.length ≤ n)
    {z : Word B} (h : star G z) (u v : Word B) (eq : z = u ++ v) :
    ∃ p q, v = p ++ q ∧ p.length ≤ n ∧ star G (u ++ p) ∧ star G q := by
  induction h generalizing u v with
  | nil =>
    symm at eq
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp eq
    exact ⟨[],[],rfl,Nat.zero_le _,.nil,.nil⟩
  | @cons d z hd hz ih =>
    rcases List.append_eq_append_iff.mp eq with ⟨r,rfl,er⟩ | ⟨r,rfl,rfl⟩
    · obtain ⟨p,q,rfl,hp,h₁,h₂⟩ := ih r v er
      refine ⟨p,q,rfl,hp,?_,h₂⟩
      rw [List.append_assoc]
      exact .cons hd h₁
    · have le := bound _ hd
      rw [List.length_append] at le
      refine ⟨r,z,rfl,by omega,?_,hz⟩
      simpa using (Iter.cons hd (Iter.nil (L := fun d => d ∈ G)))

/-- If the central word is long enough, the cut can be chosen inside it. -/
private theorem inside {G : List (Word B)} {n : Nat} (bound : ∀ d ∈ G, d.length ≤ n)
    (f : A → B) (u v : Word B) (w : Word A) (le : n ≤ w.length)
    (h : star G (u ++ w.map f ++ v)) :
    ∃ p q, w = p ++ q ∧ p.length ≤ n ∧
      star G (u ++ p.map f) ∧ star G (q.map f ++ v) := by
  obtain ⟨a,b,eq,size,h₁,h₂⟩ := cut bound h u (w.map f ++ v) (List.append_assoc ..)
  rcases List.append_eq_append_iff.mp eq.symm with ⟨r,e,rfl⟩ | ⟨r,rfl,rfl⟩
  · obtain ⟨p,q,rfl,rfl,rfl⟩ := List.map_eq_append_iff.mp e
    exact ⟨p,q,rfl,by simpa using size,h₁,h₂⟩
  · simp only [List.length_append,List.length_map] at size
    have er : r = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst r
    exact ⟨w,[],(List.append_nil _).symm,by omega,by simpa using h₁,h₂⟩

/-- Letter maps reflect a given factorization by pulling back its cuts. -/
private theorem pull_star {G : List (Word B)} {D : List (Word A)} {f : A → B}
    (spec : ∀ w, w ∈ D ↔ w.map f ∈ G) (w : Word A) :
    star D w ↔ star G (w.map f) := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | cons hd _ ih =>
      rw [List.map_append]
      exact .cons ((spec _).mp hd) ih
  · intro h
    generalize he : w.map f = z at h
    induction h generalizing w with
    | nil =>
      have e : w = [] := List.map_eq_nil_iff.mp he
      subst w
      exact .nil
    | @cons d z hd _ ih =>
      obtain ⟨p,q,rfl,rfl,hq⟩ := List.map_eq_append_iff.mp he
      exact .cons ((spec p).mpr hd) (ih q hq)

private theorem split_word {G : List (Word B)} {n : Nat} (bound : ∀ d ∈ G, d.length ≤ n)
    (f : A → B) (u v : Word B) (w : Word A) (long : n+n ≤ w.length)
    (h : star G (u ++ w.map f ++ v)) :
    ∃ p m q, w = p ++ (m ++ q) ∧ p.length ≤ n ∧ q.length ≤ n ∧
      star G (u ++ p.map f) ∧ star G (m.map f) ∧ star G (q.map f ++ v) := by
  obtain ⟨p,t,rfl,hp,h₁,h₂⟩ := inside bound f u v w (by omega) h
  rw [List.length_append] at long
  have split : ∃ l r, t = l ++ r ∧ r.length = n := by
    refine ⟨_,_,(List.take_append_drop (t.length-n) t).symm,?_⟩
    rw [List.length_drop]
    omega
  obtain ⟨l,r,rfl,hr⟩ := split
  rw [List.map_append] at h₂
  obtain ⟨s,q,rfl,_,h₃,h₄⟩ := inside bound f (l.map f) v r (by omega) h₂
  rw [List.length_append] at hr
  exact ⟨p,l++s,q,by simp, hp,by omega,h₁,by rwa [List.map_append],h₄⟩

/-- A two-sided test using arbitrary fixed contexts and a letter map. -/
def test (f : A → B) (G : List (Word B)) (u v : Word B) : Lang A :=
  fun w => Iter (fun d => d ∈ G) (u ++ w.map f ++ v)

/-- A fixed letter map and list of generators need just one dictionary
on the input alphabet, simultaneously for all left and right contexts. -/
theorem uniform (ha : Listed A) (f : A → B) (G : List (Word B)) :
    ∃ D : List (Word A), (∀ w, w ∈ D ↔ w.map f ∈ G) ∧
      ∀ u v : Word B, ∃ s : Side A, ∀ w, test f G u v w ↔ side D s w := by
  obtain ⟨n,bound⟩ := bounded G
  obtain ⟨D,hD⟩ := finitePart ha n (fun w => w.map f ∈ G)
  have spec (w : Word A) : w ∈ D ↔ w.map f ∈ G := by
    rw [hD]
    exact ⟨And.right,fun h => ⟨by simpa using bound _ h,h⟩⟩
  refine ⟨D,spec,fun u v => ?_⟩
  obtain ⟨E,hE⟩ := finitePart ha (n+n) (test f G u v)
  obtain ⟨P,hP⟩ := finitePart ha n (fun w => star G (u ++ w.map f))
  obtain ⟨Q,hQ⟩ := finitePart ha n (fun w => star G (w.map f ++ v))
  refine ⟨⟨E,P,Q⟩,fun w => ?_⟩
  constructor
  · intro h
    by_cases short : w.length ≤ n+n
    · exact .inl ((hE w).mpr ⟨short,h⟩)
    obtain ⟨p,m,q,rfl,hp,hq,h₁,h₂,h₃⟩ := split_word bound f u v w (by omega) h
    exact .inr ⟨p,m++q,(hP p).mpr ⟨hp,h₁⟩,
      ⟨m,q,(pull_star spec m).mpr h₂,(hQ q).mpr ⟨hq,h₃⟩,rfl⟩,rfl⟩
  · rintro (he | ⟨p,_,hp,⟨m,q,hm,hq,rfl⟩,rfl⟩)
    · exact ((hE w).mp he).2
    · have h₁ := ((hP p).mp hp).2
      have h₂ := (pull_star spec m).mp hm
      have h₃ := ((hQ q).mp hq).2
      simpa [test,star,List.map_append,List.append_assoc] using h₁.append (h₂.append h₃)

/-- A single residual, even after a noninjective letter map, is a side. -/
theorem one (ha : Listed A) (f : A → B) (G : List (Word B)) (u v : Word B) :
    ∃ (D : List (Word A)) (s : Side A), ∀ w,
      Iter (fun d => d ∈ G) (u ++ w.map f ++ v) ↔ side D s w := by
  obtain ⟨D,_,h⟩ := uniform ha f G
  exact ⟨D,h u v⟩

/-- Each test may use its own output alphabet and data. -/
structure Test (A : Type) where
  Alphabet : Type
  letters : A → Alphabet
  dictionary : List (Word Alphabet)
  left : Word Alphabet
  right : Word Alphabet

def Test.accepts (t : Test A) : Lang A := test t.letters t.dictionary t.left t.right

theorem union (ha : Listed A) (ts : List (Test A)) :
    ∃ ps : List (List (Word A) × Side A), ∀ w,
      (∃ t ∈ ts, t.accepts w) ↔ ∃ p ∈ ps, side p.1 p.2 w := by
  induction ts with
  | nil => exact ⟨[],by simp⟩
  | cons t ts ih =>
    obtain ⟨D,s,h⟩ := one ha t.letters t.dictionary t.left t.right
    obtain ⟨ps,hps⟩ := ih
    refine ⟨(D,s) :: ps,fun w => ?_⟩
    have ht : t.accepts w ↔ side D s w := h w
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,ht,hps]

/-- The obstruction persists under finite unions, varying the alphabets,
letter maps, generators and contexts independently from term to term. -/
theorem no_even_union :
    ¬ ∃ ts : List (Test Bool), ∀ w, evenMarked w ↔ ∃ t ∈ ts, t.accepts w := by
  rintro ⟨ts,h⟩
  obtain ⟨ps,hps⟩ := union ⟨[false,true],by intro b; cases b <;> simp⟩ ts
  exact no_single_side ⟨ps,fun w => (h w).trans (hps w)⟩

theorem no_even (f : Bool → B) (G : List (Word B)) (u v : Word B) :
    ¬ ∀ w, evenMarked w ↔ Iter (fun d => d ∈ G) (u ++ w.map f ++ v) := by
  intro h
  let t : Test Bool := ⟨B,f,G,u,v⟩
  apply no_even_union
  exact ⟨[t],fun w => by simpa using (show evenMarked w ↔ t.accepts w from h w)⟩

/-!
## Converse with one extra letter

Use two markers on the left and three on the right. In the absence
of input letters, five markers can also split in the order three, two.
This case has the same effect, because both outside words are empty.
-/

namespace Marker

private def front (u : Word A) : Word (Option A) := none :: none :: u.map some
private def back (u : Word A) : Word (Option A) := u.map some ++ [none,none,none]
private def frame (u : Word A) : Word (Option A) := none :: none :: back u

variable (D : List (Word A)) (s : Side A)

/-- The alphabet is extended by one fresh letter. -/
def generators : List (Word (Option A)) :=
  D.map (List.map some) ++ s.initial.map front ++ s.final.map back ++ s.direct.map frame

private theorem mem (w : Word (Option A)) :
    w ∈ generators D s ↔
      (∃ d ∈ D, d.map some = w) ∨ (∃ p ∈ s.initial, front p = w) ∨
      (∃ q ∈ s.final, back q = w) ∨ (∃ e ∈ s.direct, frame e = w) := by
  simp only [generators,List.mem_append,List.mem_map,or_assoc]

private theorem tiny {z : Word (Option A)} (h : star (generators D s) z) :
    z ≠ [none] ∧ (z = [none,none] → [] ∈ s.initial) := by
  induction h with
  | nil => simp
  | @cons p z hp _ ih =>
    rcases (mem D s _).mp hp with ⟨d,_,rfl⟩ | ⟨a,ha,rfl⟩ | ⟨b,_,rfl⟩ | ⟨e,_,rfl⟩
    · cases d with
      | nil => exact ih
      | cons => simp
    · cases a <;> simp_all [front]
    · cases b <;> simp [back]
    · cases e <;> simp [frame,back]

private theorem strip {x w : Word A} {t : Word (Option A)}
    (h : x.map some ++ t = back w) :
    ∃ v, w = x ++ v ∧ t = back v := by
  induction x generalizing w with
  | nil => exact ⟨w,rfl,h⟩
  | cons a x ih =>
    cases w with
    | nil => simp [back] at h
    | cons b w =>
      have split : a = b ∧ x.map some ++ t = back w := by simpa [back] using h
      obtain ⟨v,rfl,rfl⟩ := ih split.2
      exact ⟨v,by rw [split.1]; rfl,rfl⟩

private theorem ends {x w : Word A} {t : Word (Option A)}
    (h : back x ++ t = back w) : w = x := by
  unfold back at h
  rw [List.append_assoc] at h
  obtain ⟨v,e,k⟩ := strip h
  cases v with
  | nil => simpa using e
  | cons => simp [back] at k

private theorem finish {z : Word (Option A)} (h : star (generators D s) z)
    (w : Word A) (eq : z = back w) :
    join (star D) (fun q => q ∈ s.final) w := by
  induction h generalizing w with
  | nil => simp [back] at eq
  | @cons p z hp rest ih =>
    rcases (mem D s _).mp hp with ⟨d,hd,rfl⟩ | ⟨a,_,rfl⟩ | ⟨b,hb,rfl⟩ | ⟨e,_,rfl⟩
    · obtain ⟨v,rfl,hv⟩ := strip eq
      obtain ⟨m,q,hm,hq,rfl⟩ := ih v hv
      exact ⟨d++m,q,.cons hd hm,hq,(List.append_assoc ..).symm⟩
    · have ne := (tiny D s rest).1
      cases w <;> cases a <;> simp [front,back,ne] at eq
    · obtain rfl := ends eq
      exact ⟨[],_,.nil,hb,rfl⟩
    · cases w <;> cases e <;> simp [frame,back] at eq

private theorem read {z : Word (Option A)} (h : star (generators D s) z)
    (w : Word A) (eq : z = frame w) : side D s w := by
  induction h with
  | nil => contradiction
  | @cons p z hp rest ih =>
    rcases (mem D s _).mp hp with ⟨d,_,rfl⟩ | ⟨a,ha,rfl⟩ | ⟨b,hb,rfl⟩ | ⟨e,he,rfl⟩
    · cases d with
      | nil => exact ih eq
      | cons => simp [frame] at eq
    · have htail : a.map some ++ z = back w := (List.cons.inj (List.cons.inj eq).2).2
      obtain ⟨v,rfl,hv⟩ := strip htail
      exact .inr ⟨a,v,ha,finish D s rest v hv,rfl⟩
    · cases b with
      | cons => simp [back,frame] at eq
      | nil =>
        cases w with
        | cons => simp [back,frame] at eq
        | nil =>
          have two : z = [none,none] := by simpa [back,frame] using eq
          exact .inr ⟨[],[],(tiny D s rest).2 two,⟨[],[],.nil,hb,rfl⟩,rfl⟩
    · have htail : back e ++ z = back w := (List.cons.inj (List.cons.inj eq).2).2
      exact .inl (by rw [ends htail]; exact he)

/-- The two fixed outside words use a single fresh letter. -/
theorem decode (w : Word A) :
    Iter (fun d => d ∈ generators D s)
      ([none,none] ++ w.map some ++ [none,none,none]) ↔ side D s w := by
  change star (generators D s) (frame w) ↔ _
  refine ⟨fun h => read D s h w rfl,?_⟩
  have token (p : Word (Option A)) (hp : p ∈ generators D s) :
      star (generators D s) p := by
    simpa using (Iter.cons hp (Iter.nil (L := fun d => d ∈ generators D s)))
  rintro (he | ⟨p,_,hp,⟨m,q,hm,hq,rfl⟩,rfl⟩)
  · exact token _ ((mem D s _).mpr (.inr (.inr (.inr ⟨w,he,rfl⟩))))
  · have h₁ := token _ ((mem D s _).mpr (.inr (.inl ⟨p,hp,rfl⟩)))
    have h₂ : star (generators D s) (m.map some) := by
      induction hm with
      | nil => exact .nil
      | @cons d m hd _ ih =>
        rw [List.map_append]
        exact (token _ ((mem D s _).mpr (.inl ⟨d,hd,rfl⟩))).append ih
    have h₃ := token _ ((mem D s _).mpr (.inr (.inr (.inl ⟨q,hq,rfl⟩))))
    simpa [frame,front,back] using h₁.append (h₂.append h₃)

end Marker

/-- Single residual tests characterize positive sides on a finite alphabet. -/
theorem iff_side (ha : Listed A) (L : Lang A) :
    (∃ t : Test A, ∀ w, L w ↔ t.accepts w) ↔
      ∃ (D : List (Word A)) (s : Side A), ∀ w, L w ↔ side D s w := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨D,s,k⟩ := one ha t.letters t.dictionary t.left t.right
    exact ⟨D,s,fun w => (h w).trans (k w)⟩
  · rintro ⟨D,s,h⟩
    exact ⟨⟨Option A,some,Marker.generators D s,[none,none],[none,none,none]⟩,
      fun w => (h w).trans (Marker.decode D s w).symm⟩

/-- Every test can be reduced to one new letter, the inclusion map and
the same two fixed outside words, replacing only its finite dictionary. -/
theorem normalize (ha : Listed A) (f : A → B) (G : List (Word B)) (u v : Word B) :
    ∃ D : List (Word (Option A)), ∀ w : Word A,
      Iter (fun d => d ∈ G) (u ++ w.map f ++ v) ↔
      Iter (fun d => d ∈ D) ([none,none] ++ w.map some ++ [none,none,none]) := by
  obtain ⟨D,s,h⟩ := one ha f G u v
  exact ⟨Marker.generators D s,fun w => (h w).trans (Marker.decode D s w).symm⟩

/-!
## Omitting intersection from the closure operations

Even if arbitrary word quotients, arbitrary letter maps and finite unions
are allowed at any stage, these operations alone give precisely finite
unions of single sides.
-/

inductive WithoutIntersection : {A : Type} → Lang A → Prop where
  | dict {A : Type} (ha : Listed A) (G : List (Word A)) :
      WithoutIntersection (Iter (fun d => d ∈ G))
  | left {A : Type} (u : Word A) {L : Lang A} :
      WithoutIntersection L → WithoutIntersection (fun w => L (u ++ w))
  | right {A : Type} (v : Word A) {L : Lang A} :
      WithoutIntersection L → WithoutIntersection (fun w => L (w ++ v))
  | pull {A B : Type} (ha : Listed A) (f : A → B) {L : Lang B} :
      WithoutIntersection L → WithoutIntersection (fun w => L (w.map f))
  | add {A : Type} {L K : Lang A} :
      WithoutIntersection L → WithoutIntersection K → WithoutIntersection (either L K)

private theorem mapped (ts : List (Test A)) (g : Test A → Test B) (w : Word B) :
    (∃ t ∈ ts.map g, t.accepts w) ↔ ∃ t ∈ ts, (g t).accepts w := by
  constructor
  · rintro ⟨t,ht,hw⟩
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
    exact ⟨r,hr,hw⟩
  · rintro ⟨t,ht,hw⟩
    exact ⟨g t,List.mem_map_of_mem ht,hw⟩

private theorem tests {L : Lang A} (h : WithoutIntersection L) :
    ∃ ts : List (Test A), ∀ w, L w ↔ ∃ t ∈ ts, t.accepts w := by
  induction h with
  | @dict X _ G =>
    refine ⟨[⟨X,id,G,[],[]⟩],fun w => ?_⟩
    simp [Test.accepts,test]
  | @left X u L _ ih =>
    obtain ⟨ts,h⟩ := ih
    refine ⟨ts.map fun t => {t with left := t.left ++ u.map t.letters},fun w => ?_⟩
    rw [mapped]
    simp [h,Test.accepts,test,List.append_assoc]
  | @right X v L _ ih =>
    obtain ⟨ts,h⟩ := ih
    refine ⟨ts.map fun t => {t with right := v.map t.letters ++ t.right},fun w => ?_⟩
    rw [mapped]
    simp [h,Test.accepts,test,List.append_assoc]
  | @pull X Y _ f L _ ih =>
    obtain ⟨ts,h⟩ := ih
    refine ⟨ts.map fun t => (⟨t.Alphabet,t.letters ∘ f,t.dictionary,t.left,t.right⟩ : Test X),
      fun w => ?_⟩
    rw [mapped]
    simp [h,Test.accepts,test]
  | add _ _ ih jh =>
    obtain ⟨ts,h⟩ := ih
    obtain ⟨us,k⟩ := jh
    exact ⟨ts++us,fun w => by simp [either,h,k,or_and_right,exists_or]⟩

private theorem generated_side (ha : Listed A) (D : List (Word A)) (s : Side A) :
    WithoutIntersection (side D s) := by
  have ho : Listed (Option A) := by
    obtain ⟨xs,h⟩ := ha
    exact ⟨none :: xs.map some,fun x => by cases x <;> simp [h]⟩
  rw [← GSH.ext (Marker.decode D s)]
  exact .pull ha some (.right [none,none,none] (.left [none,none]
    (.dict ho (Marker.generators D s))))

theorem iff_union (ha : Listed A) (L : Lang A) :
    WithoutIntersection L ↔
      ∃ ps : List (List (Word A) × Side A), ∀ w, L w ↔ ∃ p ∈ ps, side p.1 p.2 w := by
  constructor
  · intro h
    obtain ⟨ts,ht⟩ := tests h
    obtain ⟨ps,hp⟩ := union ha ts
    exact ⟨ps,fun w => (ht w).trans (hp w)⟩
  · rintro ⟨ps,hp⟩
    rw [GSH.ext hp]
    clear hp
    induction ps with
    | nil =>
      have eq : (fun w : Word A => ∃ p ∈ ([] : List (List (Word A) × Side A)),
          side p.1 p.2 w) = side [] ⟨[],[],[]⟩ := by
        apply GSH.ext
        simp [side,either,join]
      rw [eq]
      exact generated_side ha _ _
    | cons p ps ih =>
      have eq : (fun w => ∃ t ∈ p::ps, side t.1 t.2 w) =
          either (side p.1 p.2) (fun w => ∃ t ∈ ps, side t.1 t.2 w) := by
        apply GSH.ext
        simp [either,or_and_right,exists_or]
      rw [eq]
      exact .add (generated_side ha _ _) ih

theorem intersection_needed : ¬ WithoutIntersection evenMarked := by
  intro h
  exact no_single_side ((iff_union ⟨[false,true],by intro b; cases b <;> simp⟩ _).mp h)

end Residual

#check Residual.uniform
#check Residual.iff_side
#check Residual.normalize
#check Residual.iff_union
#check Residual.intersection_needed
#print axioms Residual.iff_side
#print axioms Residual.normalize
#print axioms Residual.iff_union
#print axioms Residual.intersection_needed
