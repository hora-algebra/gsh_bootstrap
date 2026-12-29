module

public import GSH.CodeBounds

@[expose] public section

/-!
Cylinder events under finite independent sampling. Swapping two samples
on a prescribed set of coordinates proves exact independence. All
bounds are natural-number inequalities on counts.
-/

set_option autoImplicit false
namespace GSH.Count
variable {A B I : Type}

/-- Count satisfying entries, including multiplicity in the sample. -/
noncomputable def cnt (l : List A) (P : A → Prop) :=
  mass l (fun x => ind (P x))

theorem cnt_eq {l : List A} {P Q : A → Prop} (h : ∀ x, P x ↔ Q x) :
    cnt l P = cnt l Q := by
  exact congr fun x _ => congrArg ind (propext (h x))

theorem cnt_le {l : List A} {P Q : A → Prop} (h : ∀ x, P x → Q x) :
    cnt l P ≤ cnt l Q := by
  apply mono
  intro x _
  by_cases p : P x
  · simp [yes p, yes (h x p)]
  · simp [no p]

theorem cnt_le_length (l : List A) (P : A → Prop) : cnt l P ≤ l.length := by
  apply Nat.le_trans (cnt_le (Q:=fun _ => True) fun _ _ => trivial)
  simp [cnt,yes trivial,const]

theorem cnt_split (l : List A) (P : A → Prop) :
    cnt l P + cnt l (fun x => ¬P x) = l.length := split l P

theorem cnt_not (l : List A) (P : A → Prop) :
    cnt l (fun x => ¬P x) = l.length - cnt l P := by
  have := cnt_split l P
  omega

theorem cnt_any (l : List A) (s : List B) (P : B → A → Prop) :
    cnt l (fun x => ∃ i ∈ s, P i x) ≤ mass s (fun i => cnt l (P i)) := by
  unfold cnt
  rw [swap s l (fun i x => ind (P i x))]
  apply mono
  intro x _
  by_cases e : ∃ i ∈ s, P i x
  · rw [yes e]
    obtain ⟨i,hi,p⟩ := e
    exact Nat.le_trans (Nat.le_of_eq (yes p).symm) (le_mass (fun i => ind (P i x)) hi)
  · simp [no e]

theorem cnt_two (l : List A) {P Q R : A → Prop}
    (h : ∀ x, R x → P x ∨ Q x) : cnt l R ≤ cnt l P + cnt l Q := by
  unfold cnt
  rw [← add]
  apply mono
  intro x _
  by_cases r : R x
  · rw [yes r]
    rcases h x r with p|q
    · rw [yes p]; omega
    · rw [yes q]; omega
  · simp [no r]

theorem cnt_exists {l : List A} {P : A → Prop} (h : cnt l P < l.length) :
    ∃ x ∈ l, ¬P x := by
  apply Classical.byContradiction
  intro e
  have hn (x : A) (hx : x ∈ l) : P x := Classical.byContradiction fun h => e ⟨x,hx,h⟩
  have es : cnt l P = mass l (fun _ => 1) := congr fun x hx => yes (hn _ hx)
  rw [es,const,Nat.mul_one] at h
  exact Nat.lt_irrefl _ h

theorem cnt_exists_many {l : List A} {s : List B} {P : B → A → Prop} {K : Nat}
    (hs : s.length < K) (hl : 0 < l.length)
    (b : ∀ i ∈ s, K * cnt l (P i) ≤ l.length) :
    ∃ x ∈ l, ∀ i ∈ s, ¬P i x := by
  have e := Nat.le_trans (Nat.mul_le_mul_left K (cnt_any l s P)) (bound b)
  have t := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt e (Nat.mul_lt_mul_of_pos_right hs hl))
  obtain ⟨x,hx,h⟩ := cnt_exists t
  exact ⟨x,hx,fun i hi p => h ⟨_,hi,p⟩⟩

/-- P only uses coordinates in S. -/
def Uses (P : (I → A) → Prop) (S : I → Prop) : Prop :=
  ∀ x y : I → A, (∀ i, S i → x i = y i) → (P x ↔ P y)

theorem Uses.neg {P : (I → A) → Prop} {S : I → Prop} (h : Uses P S) :
    Uses (fun x => ¬P x) S := fun x y e => not_congr (h x y e)

theorem Uses.expand {P : (I → A) → Prop} {S T : I → Prop} (h : Uses P S)
    (k : ∀ i, S i → T i) : Uses P T := fun x y e => h x y (fun _ hi => e _ (k _ hi))

open Classical in
noncomputable def mix (S : I → Prop) (x y : I → A) : I → A :=
  fun i => if S i then x i else y i

section
variable [DecidableEq I]

theorem draws_mix (s : List A) (d : A) (l : List I) (S : I → Prop)
    (F : (I → A) → (I → A) → Nat) :
    mass (draws s d l) (fun x =>
      mass (draws s d l) (fun y => F (mix S x y) (mix S y x))) =
      mass (draws s d l) (fun x => mass (draws s d l) (F x)) := by
  classical
  induction l generalizing F with
  | nil =>
    have h (x : I → A) : mix S x x = x := by funext i; simp [mix]
    simp [draws,mass,h]
  | cons i l ih =>
    let w := draws s d l
    have step (G : (I → A) → (I → A) → Nat) :
        mass (draws s d (i::l)) (fun x => mass (draws s d (i::l)) (G x)) =
        mass s (fun a => mass s (fun b => mass w (fun x =>
            mass w (fun y => G (setAt x i a) (setAt y i b))))) := by
      simp only [draws_cons]
      exact congr fun a _ => swap w s (fun x b =>
        mass w (fun y => G (setAt x i a) (setAt y i b)))
    rw [step (fun x y => F (mix S x y) (mix S y x)),step F]
    by_cases h : S i
    · have m (x y : I → A) (a b : A) :
          mix S (setAt x i a) (setAt y i b) = setAt (mix S x y) i a := by
        funext j
        by_cases e : j=i <;> simp [mix,setAt,e,h]
      simp only [m]
      exact congr fun a _ => congr fun b _ => ih (fun x y => F (setAt x i a) (setAt y i b))
    · have m (x y : I → A) (a b : A) :
          mix S (setAt x i a) (setAt y i b) = setAt (mix S x y) i b := by
        funext j
        by_cases e : j=i <;> simp [mix,setAt,e,h]
      simp only [m]
      rw [swap s s (fun a b => mass w (fun x =>
        mass w (fun y => F (setAt x i a) (setAt y i b))))]
      exact congr fun a _ => congr fun b _ => ih (fun x y => F (setAt x i b) (setAt y i a))

theorem independent (s : List A) (d : A) (l : List I)
    {P Q : (I → A) → Prop} {S T : I → Prop}
    (p : Uses P S) (q : Uses Q T) (sep : ∀ i, S i → T i → False) :
    let xs := draws s d l
    cnt xs (fun x => P x ∧ Q x) * xs.length = cnt xs P * cnt xs Q := by
  classical
  intro xs
  have e := draws_mix s d l S (fun x _ => ind (P x ∧ Q x))
  have eq (x y : I → A) : ind (P (mix S x y) ∧ Q (mix S x y)) = ind (P x) * ind (Q y) := by
    rw [p _ x (fun i hi => by simp [mix,hi]),
        q _ y (fun i hi => by simp [mix,show ¬S i from fun h => sep i h hi]),ind_mul]
  simp only [eq,const,mul,mul'] at e
  simp only [xs,cnt]
  rw [Nat.mul_comm _ (draws s d l).length]
  exact e.symm

end
end GSH.Count


namespace GSH.Count
variable {A B I : Type} [DecidableEq I]

theorem miss_pow (s : List A) (d : A) (l : List I)
    (hl : 0 < (draws s d l).length)
    {M : Nat} {r : List B} (nd : r.Nodup)
    (P : B → (I → A) → Prop) (S : B → I → Prop)
    (loc : ∀ a ∈ r, Uses (P a) (S a))
    (sep : ∀ a ∈ r, ∀ b ∈ r, a ≠ b → ∀ i, S a i → S b i → False)
    (ok : ∀ a ∈ r, (draws s d l).length ≤ M * cnt (draws s d l) (P a)) :
    (M+1)^r.length * cnt (draws s d l) (fun x => ∀ i ∈ r, ¬P i x) ≤
      M^r.length * (draws s d l).length := by
  let xs := draws s d l
  induction r with
  | nil => simp [cnt,ind,const]
  | cons i t ih =>
    obtain ⟨n,nd⟩ := List.nodup_cons.mp nd
    have recur := ih nd (fun a h => loc a (.tail _ h))
      (fun a ha b hb => sep a (.tail _ ha) b (.tail _ hb)) (fun a h => ok a (.tail _ h))
    let Q (x : I → A) := ∀ j ∈ t, ¬ P j x
    have e : Uses Q (fun z => ∃ j ∈ t, S j z) := by
      intro x y e
      exact forall_congr' fun j => forall_congr' fun hj =>
        (loc _ (.tail _ hj)).neg x y (fun u hu => e u ⟨j,hj,hu⟩)
    have eq : cnt xs (fun x => ¬P i x ∧ Q x) * xs.length =
        cnt xs (fun x => ¬P i x) * cnt xs Q := by
      apply independent s d l (loc i (.head _)).neg e
      rintro z hz ⟨j,hj,h⟩
      exact sep i (.head _) j (.tail _ hj) (fun eq => n (eq ▸ hj)) z hz h
    have u : (M+1)*cnt xs (fun x => ¬P i x) ≤ M * xs.length := by
      have a : xs.length ≤ M * cnt xs (P i) := ok i (.head _)
      have b := cnt_le_length xs (P i)
      have c := cnt_split xs (P i)
      rw [← c,Nat.mul_add,Nat.add_mul,Nat.one_mul]
      omega
    have step := Nat.mul_le_mul u recur
    simp only [List.forall_mem_cons,List.length_cons,Nat.pow_succ']
    apply Nat.le_of_mul_le_mul_right _ hl
    change _ * cnt xs (fun x => ¬P i x ∧ Q x) * xs.length ≤ _ * xs.length * xs.length
    rw [Nat.mul_assoc,eq]
    change (M+1) * _ * (_ * cnt xs Q) ≤ _
    change _ * ((M+1)^_ * cnt xs Q) ≤ _ * (M^_ * xs.length) at step
    grind

theorem miss_blocks (s : List A) (d : A) (l : List I)
    (hl : 0 < (draws s d l).length)
    {M : Nat} (hm : 0 < M) {r : List B} (nd : r.Nodup)
    (P : B → (I → A) → Prop) (S : B → I → Prop)
    (loc : ∀ a ∈ r, Uses (P a) (S a))
    (sep : ∀ a ∈ r, ∀ b ∈ r, a ≠ b → ∀ i, S a i → S b i → False)
    (ok : ∀ a ∈ r, (draws s d l).length ≤ M * cnt (draws s d l) (P a))
    (n : Nat) (length : r.length = M*n) :
    2^n * cnt (draws s d l) (fun x => ∀ i ∈ r, ¬P i x) ≤ (draws s d l).length := by
  have e := miss_pow s d l hl nd P S loc sep ok
  have h := drop_blocks (x:=M) (y:=M+1) (by simp [Nat.mul_add]) hm n
  rw [length] at e
  have z := Nat.le_trans (Nat.mul_le_mul_right _ h) e
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hm (n:=M*n))
  rw [← Nat.mul_assoc,Nat.mul_comm _ (2^n)]
  exact z

theorem prescribed (s : List A) (d : A) {l : List I} (nd : l.Nodup)
    (a : A) (ha : a ∈ s) (r : List I) (sub : ∀ i ∈ r, i ∈ l)
    {k : Nat} (hk : r.length ≤ k) :
    (draws s d l).length ≤ s.length^k *
      cnt (draws s d l) (fun x => ∀ i ∈ r, x i=a) := by
  obtain ⟨t,n,len,h⟩ := thin r
  have e := all_mass s d nd n (fun i hi => sub i ((h i).mp hi)) (fun x => x=a)
  have c : 1 ≤ mass s (fun x => ind (x=a)) :=
    Nat.le_trans (Nat.le_of_eq (yes (Eq.refl a)).symm) (le_mass (fun x => ind (x=a)) ha)
  have pos := List.length_pos_of_mem ha
  simp only [h] at e
  rw [Nat.mul_comm] at e
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos (Nat.le_trans len hk)))
  unfold cnt
  rw [e]
  exact Nat.le_mul_of_pos_right _ (Nat.pow_pos c)

end GSH.Count
