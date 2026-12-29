module

public import Std

@[expose] public section

/-!
Elementary finite counting used to keep losses independent of the size
of a future alphabet. Small is a covering notion. The covering list need
not have distinct entries and no ambient enumeration is required.
-/

set_option autoImplicit false
namespace GSH.Mix

variable {A B : Type} {m n d : Nat} {p q : A → Prop}

def Small (P : A → Prop) (n : Nat) : Prop :=
  ∃ l : List A, l.length ≤ n ∧ ∀ x, P x → x ∈ l

theorem Small.implies (h : Small p n) (pq : ∀ x, q x → p x) : Small q n := by
  obtain ⟨l,ll,cover⟩ := h
  exact ⟨l,ll,fun x hx => cover x (pq x hx)⟩

theorem Small.mono (h : Small p n) (nm : n ≤ m) : Small p m := by
  obtain ⟨l,ll,cover⟩ := h
  exact ⟨l,by omega,cover⟩

theorem Small.empty (h : ∀ x, ¬p x) : Small p n :=
  ⟨[], Nat.zero_le _, fun x hx => False.elim (h x hx)⟩

theorem Small.unique (h : ∀ x y, p x → p y → x=y) : Small p 1 := by
  by_cases yes : ∃ x, p x
  · obtain ⟨x,hx⟩ := yes
    refine ⟨[x],by simp,?_⟩
    intro y hy
    simp [h y x hy hx]
  · exact Small.empty fun x hx => yes ⟨x,hx⟩

theorem Small.or (a : Small p m) (b : Small q n) :
    Small (fun x => p x ∨ q x) (m+n) := by
  obtain ⟨l,ll,cover⟩ := a
  obtain ⟨r,rr,use⟩ := b
  refine ⟨l++r,by rw [List.length_append]; omega,?_⟩
  intro x h
  rw [List.mem_append]
  exact Or.imp (cover x) (use x) h

theorem Small.overList {r : A → B → Prop} (l : List A)
    (step : ∀ x, x ∈ l → Small (r x) n) :
    Small (fun y => ∃ x, x ∈ l ∧ r x y) (l.length*n) := by
  induction l with
  | nil => exact Small.empty (by simp)
  | cons x xs ih =>
    have a := step x (by simp)
    have b := ih (fun x hx => step x (by simp [hx]))
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    apply (a.or b).implies
    rintro y ⟨z,hz,ry⟩
    simp only [List.mem_cons] at hz
    rcases hz with h | h
    · exact Or.inl (h ▸ ry)
    · exact Or.inr ⟨z,h,ry⟩

theorem Small.bind {r : A → B → Prop} (a : Small p m)
    (step : ∀ x, p x → Small (r x) n) :
    Small (fun y => ∃ x, p x ∧ r x y) (m*n) := by
  obtain ⟨l,ll,cover⟩ := a
  have s : ∀ x, x ∈ l → Small (fun y => p x ∧ r x y) n := by
    intro x _
    by_cases hx : p x
    · exact (step x hx).implies (fun _ h => h.2)
    · exact Small.empty (fun _ h => hx h.1)
  have b := Small.overList (r := fun x y => p x ∧ r x y) l s
  apply (b.mono (Nat.mul_le_mul_right n ll)).implies
  rintro y ⟨z,hz,ry⟩
  exact ⟨z,cover z hz,hz,ry⟩

theorem Small.image (a : Small p m) (f : A → B) :
    Small (fun b => ∃ x, p x ∧ f x = b) m := by
  obtain ⟨l,ll,cover⟩ := a
  refine ⟨l.map f,by simpa using ll,?_⟩
  rintro b ⟨x,hx,eq⟩
  exact List.mem_map.mpr ⟨x,cover x hx,eq⟩

theorem Small.inverse {r : B → Prop} (a : Small p m) (f : B → A)
    (hits : ∀ x, r x → p (f x))
    (unique : ∀ x y, r x → r y → f x = f y → x = y) : Small r m := by
  have inv : ∀ z, p z → Small (fun y => r y ∧ f y = z) 1 := by
    intro z _
    apply Small.unique
    intro x y hx hy
    exact unique x y hx.1 hy.1 (hx.2.trans hy.2.symm)
  have b := a.bind (r := fun z y => r y ∧ f y = z) inv
  rw [Nat.mul_one] at b
  exact b.implies (fun x hx => ⟨f x,hits x hx,hx,rfl⟩)

theorem Small.build (bound : ∀ l : List A, l.Nodup → (∀ x, x ∈ l → p x) → l.length ≤ n) :
    Small p n := by
  induction n generalizing p with
  | zero =>
    apply Small.empty
    intro x hx
    have h := bound [x] (by simp) (by simpa)
    simp at h
  | succ n ih =>
    by_cases yes : ∃ x, p x
    · obtain ⟨x,hx⟩ := yes
      have tail : Small (fun y => y ≠ x ∧ p y) n := by
        apply ih
        intro l nd all
        have nn : x ∉ l := fun h => (all x h).1 rfl
        have larger := bound (x :: l) (List.nodup_cons.mpr ⟨nn,nd⟩)
          (by
            intro y hy
            rcases List.mem_cons.mp hy with eq | mem
            · exact eq.symm ▸ hx
            · exact (all y mem).2)
        rw [List.length_cons] at larger
        omega
      obtain ⟨l,ll,cover⟩ := tail
      refine ⟨x::l,by simp; omega,?_⟩
      intro y hy
      by_cases eq : y=x
      · simp [eq]
      · exact List.mem_cons.mpr (Or.inr (cover y ⟨eq,hy⟩))
    · exact Small.empty fun x hx => yes ⟨x,hx⟩

theorem distinct_shorter {l r : List A} (nd : l.Nodup) (cover : ∀ x, x ∈ l → x ∈ r) :
    l.length ≤ r.length := by
  classical
  induction l generalizing r with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    have xr := cover x (by simp)
    have short : xs.length ≤ (r.erase x).length := by
      apply ih tail
      intro y hy
      have neq : y ≠ x := fun eq => absent (eq ▸ hy)
      exact (List.mem_erase_of_ne neq).mpr (cover y (by simp [hy]))
    have nz : r.length > 0 := by
      cases r with
      | nil => simp at xr
      | cons _ _ => simp
    rw [List.length_erase_of_mem xr] at short
    rw [List.length_cons]
    omega

theorem Small.test (a : Small p m) {l : List A} (nd : l.Nodup)
    (all : ∀ x, x ∈ l → p x) : l.length ≤ m := by
  obtain ⟨r,rr,cover⟩ := a
  exact Nat.le_trans (distinct_shorter nd (fun x hx => cover x (all x hx))) rr

theorem Small.avoid (a : Small p m) {l : List A} (nd : l.Nodup)
    (big : m < l.length) : ∃ x, x ∈ l ∧ ¬p x := by
  by_cases yes : ∃ x, x ∈ l ∧ ¬p x
  · exact yes
  · have upper := a.test nd (fun x hx => Classical.byContradiction
        (fun no => yes ⟨x,hx,no⟩))
    omega


noncomputable def hits (l : List A) (p : A → Prop) : Nat := by
  classical
  exact l.countP fun x => decide (p x)

theorem hits_cons (x : A) (l : List A) (p : A → Prop) [Decidable (p x)] :
    hits (x::l) p = hits l p + (if p x then 1 else 0) := by
  classical
  simp [hits,List.countP_cons]

theorem hits_nil (p : A → Prop) : hits [] p = 0 := by
  classical
  simp [hits]

theorem hits_mono {l : List A} (h : ∀ x, x ∈ l → p x → q x) :
    hits l p ≤ hits l q := by
  classical
  unfold hits
  apply List.countP_mono_left
  intro x hx
  simpa using h x hx

theorem Small.hitsBound {l : List A} (a : Small p m) (nd : l.Nodup) : GSH.Mix.hits l p ≤ m := by
  classical
  unfold GSH.Mix.hits
  rw [List.countP_eq_length_filter]
  apply a.test (List.filter_sublist.nodup nd)
  intro x hx
  exact of_decide_eq_true (List.mem_filter.mp hx).2

def score (l : List A) (f : A → Nat) : Nat :=
  (l.map f).sum

theorem score_cons (x : A) (l : List A) (f : A → Nat) :
    score (x::l) f = f x + score l f := by
  simp [score]

theorem score_sum_cols (l : List A) (u : List B) (b : B) (edge : A → B → Prop) :
    score l (fun x => hits (b::u) (edge x)) =
    score l (fun x => hits u (edge x)) + hits l (fun x => edge x b) := by
  classical
  induction l with
  | nil => simp [score,hits_nil]
  | cons x xs ih =>
    rw [score_cons,score_cons,ih,hits_cons b,hits_cons x]
    omega

theorem score_dual (l : List A) (u : List B) (edge : A → B → Prop) :
    score l (fun x => hits u (edge x)) =
     score u (fun y => hits l (fun x => edge x y)) := by
  induction u with
  | nil =>
    induction l with
    | nil => simp [score]
    | cons x xs ih =>
      rw [score_cons,hits_nil,ih]
      simp [score]
  | cons y ys ih =>
    rw [score_sum_cols,ih,score_cons,Nat.add_comm]

theorem score_upper {l : List A} {f : A → Nat} (u : ∀ x, x ∈ l → f x ≤ n) :
    score l f ≤ n * l.length := by
  induction l with
  | nil => simp [score]
  | cons x xs ih =>
    have hx := u x (by simp)
    have prev := ih (fun y hy => u y (by simp [hy]))
    rw [score_cons,List.length_cons,Nat.mul_succ]
    omega

theorem score_lower {l : List A} {f : A → Nat} {k : Nat}
    (u : ∀ x, x ∈ l → n ≤ k * f x) : n * l.length ≤ k * score l f := by
  induction l with
  | nil => simp [score]
  | cons x xs ih =>
    have hx := u x (by simp)
    have prev := ih (fun y hy => u y (by simp [hy]))
    rw [score_cons,List.length_cons,Nat.mul_succ,Nat.mul_add]
    omega

/-- If each row carries at most d labels and each surviving label needs
a prescribed positive fraction of the rows, there are few survivors. -/
theorem Small.density {k s : Nat} (u : List B) (pos : 0 < u.length)
    (edge : A → B → Prop)
    (sparse : ∀ y, y ∈ u → Small (fun x => edge x y) d)
    (freq : ∀ x, p x → k*u.length ≤ s*hits u (edge x))
    (gap : s*d < k*(n+1)) : Small p n := by
  apply Small.build
  intro l nd all
  have upper : score u (fun y => hits l (fun x => edge x y)) ≤ d*u.length :=
    score_upper (fun y hy => (sparse y hy).hitsBound nd)
  have lower : k*u.length*l.length ≤ s*score l (fun x => hits u (edge x)) :=
    score_lower (fun x hx => freq x (all x hx))
  rw [score_dual l u edge] at lower
  have cap := Nat.le_trans lower (Nat.mul_le_mul_left s upper)
  by_cases ok : l.length ≤ n
  · exact ok
  · have small := Nat.lt_of_lt_of_le gap (Nat.mul_le_mul_left k (show n+1≤l.length by omega))
    have fail := Nat.mul_lt_mul_of_pos_right small pos
    rw [Nat.mul_assoc s d,Nat.mul_assoc k l.length,Nat.mul_comm l.length,
        ←Nat.mul_assoc k u.length] at fail
    omega

end GSH.Mix

