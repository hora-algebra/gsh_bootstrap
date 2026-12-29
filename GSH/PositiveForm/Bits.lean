module

public import GSH.Solution

@[expose] public section

/-!
# Binary readout of the affine graph

Take the parity of the output vector on a chosen set of states. The two
initial vectors give bits whose XOR is membership. A successful run to
either bit value has a description with one finite dictionary. Choosing
both initial vectors nondeterministically gives an intersection of just
two positive sides, with their initial and middle languages in common.
-/

set_option autoImplicit false
namespace GSH.PositiveForm

variable {A Q R : Type}

/-- List all words of a bounded language. -/
private theorem words (ha : Listed A) {n : Nat} {L : Lang A}
    (bound : ∀ w, L w → w.length ≤ n) : ∃ s : List (Word A), (fun w => w ∈ s) = L := by
  classical
  obtain ⟨a,h⟩ := ha
  refine ⟨(boundedWords a n).filter (fun w => decide (L w)), GSH.ext fun w => ?_⟩
  simp only [List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right, fun q => ⟨mem_boundedWords h (bound w q),q⟩⟩

private def direct (S : System A (Obs Q) R) (x : Obs Q)
    (read : Obs Q → Bool) (b : Bool) : Lang A :=
  fun w => ∃ y, read y=b ∧ S.finish (.inl x) y w

private def endings (S : System A (Obs Q) R) (read : Obs Q → Bool) (b : Bool) : Lang A :=
  fun w => ∃ y, read y=b ∧ S.last y w

private theorem read_graph (S : System A (Obs Q) R)
    {good : Obs Q ⊕ R → Lang A} (s : S.Sound) (g : S.Progress good)
    (x : Obs Q) (read : Obs Q → Bool) (b : Bool) (w : Word A) :
    either (direct S x read b)
      (join (S.send (.inl x)) (join (Iter S.dictionary) (endings S read b))) w ↔
      read (S.value (.inl x) w) = b := by
  constructor
  · rintro (⟨y,hy,h⟩ | ⟨u,v,hu,⟨p,q,hp,⟨y,hy,hq⟩,rfl⟩,rfl⟩)
    · rw [(S.graph_iff s g x y w).mp (Or.inl h),hy]
    · have hit : S.graph x y (u ++ (p ++ q)) :=
        Or.inr ⟨u,_,hu,⟨p,q,hp,hq,rfl⟩,rfl⟩
      rw [(S.graph_iff s g _ _ _).mp hit,hy]
  · intro hy
    rcases (S.graph_iff s g x _ w).mpr rfl with h | ⟨u,v,hu,⟨p,q,hp,hq,eq⟩,eq'⟩
    · exact Or.inl ⟨_,hy,h⟩
    · exact Or.inr ⟨u,v,hu,⟨p,q,hp,⟨_,hy,hq⟩,eq⟩,eq'⟩

private def dot (f x : Obs Q) : List Q → Bool
  | [] => false
  | a :: l => ((x a) && (f a)) ^^ dot f x l

private theorem dot_add (f x y : Obs Q) (l : List Q) :
    dot f (plus x y) l = (dot f x l ^^ dot f y l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [dot, ih, plus]
    cases x a <;> cases y a <;> cases f a <;>
      cases dot f x l <;> cases dot f y l <;> rfl

private theorem dot_basis [DecidableEq Q] (f : Obs Q) (q : Q) {l : List Q} (hn : l.Nodup) :
    dot f (basis q) l = if q ∈ l then f q else false := by
  induction l with
  | nil => simp [dot]
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hn
    by_cases e : q = a
    · subst a
      simp [dot, ih hl, basis, ha]
    · simp [dot, ih hl, basis, e]

/-- A single choice of middle dictionary and both initial lists works
simultaneously for all Boolean tests on the final state of the machine. -/
theorem bits (ha : Listed A) (hq : Listed Q) (C : Machine A Q) :
    ∃ (D : List (Word A)) (P : Bool → List (Word A)), ∀ f : Q → Bool,
      ∃ (E : Bool → Bool → List (Word A)) (B : Bool → List (Word A))
        (u : Word A → Bool), ∀ (w : Word A) (i b : Bool),
        side D ⟨E i b,P i,B b⟩ w ↔ (u w ^^ (i && f (C.run w))) = b := by
  classical
  by_cases populated : Nonempty A
  · obtain ⟨l,hn,he⟩ := noRepeats hq
    obtain ⟨R,S,_,n,h⟩ := uniform_construction.construct populated ha Q C l hn he
    let x (i : Bool) := if i then basis C.start else zero
    have bd : ∀ w, S.dictionary w → w.length ≤ n := by
      rintro w (⟨r,m⟩|m)
      · exact h.lengths.send (.inr r) w m
      · exact h.lengths.pad w m
    obtain ⟨D,d⟩ := words ha bd
    obtain ⟨P,p⟩ := Classical.axiomOfChoice (fun i => words ha (h.lengths.send (.inl (x i))))
    refine ⟨D,P,fun f => ?_⟩
    let read (y : Obs Q) := dot f y l
    have ends (b : Bool) : ∀ w, endings S read b w → w.length ≤ n := by
      rintro w ⟨y,_,r,hf⟩
      exact h.lengths.finish (.inr r) y w hf
    have finish (i b : Bool) : ∀ w, direct S (x i) read b w → w.length ≤ n := by
      rintro w ⟨y,_,hf⟩
      exact h.lengths.finish (.inl (x i)) y w hf
    obtain ⟨B,b₀⟩ := Classical.axiomOfChoice (fun b => words ha (ends b))
    obtain ⟨E,e⟩ := Classical.axiomOfChoice (fun i =>
      Classical.axiomOfChoice (fun b => words ha (finish i b)))
    refine ⟨E,B,fun w => read (S.value (.inl zero) w),?_⟩
    intro w i b
    change either (fun z => z ∈ E i b)
      (join (fun z => z ∈ P i) (join (Iter (fun z => z ∈ D)) (fun z => z ∈ B b))) w ↔ _
    rw [d,p i,b₀ b,e i b,read_graph S h.localLaws h.coverage]
    cases i
    · simp [x]
    · simp only [x,ite_true,output_difference C S hn he h.projection w,
        read,dot_add,dot_basis f (C.run w) hn,he,ite_true,Bool.true_and]
  · let E (i b : Bool) (f : Q → Bool) : List (Word A) :=
      if (i && f (C.run []))=b then [[]] else []
    refine ⟨[],fun _ => [],fun f => ⟨fun i b => E i b f,fun _ => [],fun _ => false,?_⟩⟩
    intro w i b
    cases w with
    | nil => simp [side,either,join,E]
    | cons a _ => exact (populated ⟨a⟩).elim

private theorem merge (D : List (Word A)) (P E : Bool → List (Word A))
    (B : List (Word A)) (w : Word A) :
    side D ⟨E false ++ E true,P false ++ P true,B⟩ w ↔
      side D ⟨E false,P false,B⟩ w ∨ side D ⟨E true,P true,B⟩ w := by
  unfold side either
  simp only [List.mem_append]
  constructor
  · rintro ((h|h)|⟨p,z,h,g,e⟩)
    · exact .inl (.inl h)
    · exact .inr (.inl h)
    · rcases h with h | h
      · exact .inl (.inr ⟨_,_,h,g,e⟩)
      · exact .inr (.inr ⟨_,_,h,g,e⟩)
  · rintro ((h|⟨p,z,h,g,e⟩)|(h|⟨p,z,h,g,e⟩))
    · exact .inl (.inl h)
    · exact .inr ⟨_,_,.inl h,g,e⟩
    · exact .inl (.inr h)
    · exact .inr ⟨_,_,.inr h,g,e⟩

/-- A common prefix list and dictionary for all possible acceptance tests.
The two sides cover the whole free monoid. They overlap exactly on success. -/
theorem cover (ha : Listed A) (hq : Listed Q) (C : Machine A Q) :
    ∃ (D P : List (Word A)), ∀ f : Q → Bool,
      ∃ (E B : Bool → List (Word A)), ∀ (w : Word A),
        (side D ⟨E false,P,B false⟩ w ∨ side D ⟨E true,P,B true⟩ w) ∧
        (f (C.run w) = true ↔ side D ⟨E false,P,B false⟩ w ∧ side D ⟨E true,P,B true⟩ w) := by
  obtain ⟨D,P,h⟩ := bits ha hq C
  refine ⟨D,P false ++ P true,fun f => ?_⟩
  obtain ⟨E,B,u,obs⟩ := h f
  refine ⟨fun b => E false b ++ E true b,B,fun w => ?_⟩
  rw [merge D P (fun i => E i false), merge D P (fun i => E i true)]
  simp only [obs]
  cases u w <;> cases f (C.run w) <;> simp

end GSH.PositiveForm

namespace GSH
open PositiveForm
variable {A : Type}

/-- Every regular language is a single intersection of two ordinary
height-one expressions. They share a prefix language and a dictionary. -/
theorem single_intersection (ha : Listed A) (L : Lang A) (reg : Regular L) :
    ∃ (D P : List (Word A)) (E B : Bool → List (Word A)), ∀ w,
      (side D ⟨E false,P,B false⟩ w ∨ side D ⟨E true,P,B true⟩ w) ∧
      (L w ↔ side D ⟨E false,P,B false⟩ w ∧ side D ⟨E true,P,B true⟩ w) := by
  classical
  obtain ⟨Q,C,hq,rfl⟩ := reg
  obtain ⟨D,P,h⟩ := cover ha hq C
  obtain ⟨E,B,test⟩ := h (fun q => decide (C.accepts q))
  exact ⟨D,P,E,B,fun w => by simpa [Machine.lang] using test w⟩

/-- Symmetric difference of two expressions sharing their dictionary and
final language. Both complements have the same kind of presentation. -/
theorem xor_form (ha : Listed A) (L : Lang A) (reg : Regular L) :
    ∃ (D : List (Word A)) (P B : Bool → List (Word A)) (E : Bool → Bool → List (Word A)),
      ∀ w, ((∀ i, side D ⟨E i false,P i,B false⟩ w ↔ ¬side D ⟨E i true,P i,B true⟩ w) ∧
        (L w ↔ ¬ (side D ⟨E false true,P false,B true⟩ w ↔
                    side D ⟨E true true,P true,B true⟩ w))) := by
  classical
  obtain ⟨Q,C,hq,rfl⟩ := reg
  obtain ⟨D,P,h⟩ := bits ha hq C
  obtain ⟨E,B,u,obs⟩ := h (fun q => decide (C.accepts q))
  refine ⟨D,P,B,E,fun w => ?_⟩
  simp only [obs,Machine.lang]
  cases u w <;> by_cases e : C.accepts (C.run w) <;> simp [e]

end GSH
