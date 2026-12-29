module

public import GSH.Cyclic

@[expose] public section

/-!
Elementary counting for finite samples with repetition. A weighted sum
is a natural number. All upper and lower probability bounds use cross
multiplication. We work in Std and do not need an analytic limit lemma.
-/

set_option autoImplicit false
namespace GSH.Count
variable {α β ι κ : Type}

def mass (l : List α) (f : α → Nat) : Nat := (l.map f).sum

theorem nil (f : α → Nat) : mass [] f = 0 := rfl

theorem cons (a : α) (l : List α) (f : α → Nat) :
    mass (a::l) f = f a + mass l f := by simp [mass]

theorem append (l s : List α) (f : α → Nat) :
    mass (l ++ s) f = mass l f + mass s f := by simp [mass]

theorem map (l : List α) (g : α → β) (f : β → Nat) :
    mass (l.map g) f = mass l (fun i => f (g i)) := by simp [mass,Function.comp_def]

theorem flatMap (l : List α) (g : α → List β) (f : β → Nat) :
    mass (l.flatMap g) f = mass l (fun a => mass (g a) f) := by
  induction l with
  | nil => rfl
  | cons _ _ ih => rw [List.flatMap_cons,append,ih,cons]

theorem perm {l s : List α} (h : l.Perm s) (f : α → Nat) : mass l f = mass s f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [cons,cons,ih]
  | swap => simp only [cons]; omega
  | trans _ _ p q => exact p.trans q

theorem const (l : List α) (k : Nat) : mass l (fun _ => k) = l.length * k :=
  Cyclic.sum_const l k

theorem mono {l : List α} {f g : α → Nat} (h : ∀ i ∈ l, f i ≤ g i) :
    mass l f ≤ mass l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    rw [cons,cons]
    exact Nat.add_le_add (h _ (.head _)) (ih fun i hi => h i (.tail _ hi))

theorem congr {l : List α} {f g : α → Nat} (h : ∀ i ∈ l, f i = g i) :
    mass l f = mass l g :=
  Nat.le_antisymm (mono fun i hi => Nat.le_of_eq (h i hi))
    (mono fun i hi => Nat.le_of_eq (h i hi).symm)

theorem le_mass {l : List α} (f : α → Nat) {i : α} (h : i ∈ l) : f i ≤ mass l f := by
  classical
  rw [perm (List.perm_cons_erase h),cons]
  omega

theorem add (l : List α) (f g : α → Nat) :
    mass l (fun i => f i + g i) = mass l f + mass l g := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [cons,ih,cons,cons]; omega

theorem mul (l : List α) (k : Nat) (f : α → Nat) :
    mass l (fun i => k * f i) = k * mass l f := by
  induction l with
  | nil => simp [nil]
  | cons a l ih => rw [cons,ih,cons,Nat.mul_add]

theorem mul' (l : List α) (k : Nat) (f : α → Nat) :
    mass l (fun i => f i * k) = mass l f * k := by
  simp only [Nat.mul_comm _ k, mul]

theorem swap (l : List α) (s : List β) (f : α → β → Nat) :
    mass l (fun a => mass s (f a)) = mass s (fun b => mass l (fun a => f a b)) := by
  induction l with
  | nil => simp only [nil,const,Nat.mul_zero]
  | cons a l ih =>
    simp only [cons, ih]
    exact (add s (f a) (fun b => mass l (fun x => f x b))).symm

theorem bound {l : List α} {f : α → Nat} {m t : Nat} (h : ∀ i ∈ l, m*f i ≤ t) :
    m * mass l f ≤ l.length * t := by rw [← mul,← const]; exact mono h

open Classical in
noncomputable def ind (p : Prop) : Nat := if p then 1 else 0

theorem yes {p : Prop} (h : p) : ind p = 1 := by simp [ind,h]
theorem no {p : Prop} (h : ¬p) : ind p = 0 := by simp [ind,h]

theorem ind_mul (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  classical
  by_cases h : p <;> simp [h,ind]

theorem one_or_other (p : Prop) : ind p + ind (¬p) = 1 := by
  by_cases h : p <;> simp [h,ind]

theorem split (l : List α) (P : α → Prop) :
    mass l (fun i => ind (P i)) + mass l (fun i => ind (¬ P i)) = l.length := by
  rw [← add]
  simp only [one_or_other,const,Nat.mul_one]

theorem some_of_small (l : List α) (f : α → Nat) (k : Nat) (h : mass l f < l.length*k) :
    ∃ i ∈ l, f i < k := by
  apply Classical.byContradiction
  intro hn
  apply (Nat.not_le_of_lt h)
  rw [← const]
  exact mono fun i hi => Nat.le_of_not_lt fun hl => hn ⟨i,hi,hl⟩

/-- A union bound for two lists of bad events. They may have very
different probability bounds, with different denominators. -/
theorem avoid {l : List α} {j : List ι} {k : List κ}
    (P : α → ι → Prop) (Q : α → κ → Prop)
    {a b : Nat} (p : 2*j.length < a) (q : 2*k.length < b)
    (hp : ∀ i ∈ j, a * mass l (fun x => ind (P x i)) ≤ l.length)
    (hq : ∀ i ∈ k, b * mass l (fun x => ind (Q x i)) ≤ l.length)
    (hl : 0 < l.length) :
    ∃ x ∈ l, (∀ i ∈ j, ¬ P x i) ∧ (∀ i ∈ k, ¬ Q x i) := by
  let u (x : α) := mass j (fun i => ind (P x i))
  let v (x : α) := mass k (fun i => ind (Q x i))
  have small {γ : Type} {js : List γ} (W : α → γ → Prop)
      {d : Nat} (lt : 2*js.length < d)
      (hw : ∀ i ∈ js, d * mass l (fun x => ind (W x i)) ≤ l.length) :
      2 * mass l (fun x => mass js (fun i => ind (W x i))) < l.length := by
    rw [swap l js (fun x i => ind (W x i))]
    have hb := Nat.mul_le_mul_left 2 (bound hw)
    have hc := Nat.mul_lt_mul_of_pos_right lt hl
    apply Nat.lt_of_mul_lt_mul_left (a:=d)
    grind
  have hu : 2*mass l u < l.length := small P p hp
  have hv : 2*mass l v < l.length := small Q q hq
  have less : mass l (fun x => u x + v x) < l.length*1 := by rw [add]; omega
  obtain ⟨x,hx,h⟩ := some_of_small l _ 1 less
  refine ⟨x,hx,fun i hi e => ?_,fun i hi e => ?_⟩
  · have hh : ind (P x i) ≤ u x := le_mass (fun i => ind (P x i)) hi
    rw [yes e] at hh
    omega
  · have hh : ind (Q x i) ≤ v x := le_mass (fun i => ind (Q x i)) hi
    rw [yes e] at hh
    omega

/-- A list of all functions with the indicated values on a finite set of
indices, with fixed defaults off the set. The probability space is the list. -/
def setAt [DecidableEq ι] (x : ι → α) (i : ι) (a : α) : ι → α :=
  fun j => if j = i then a else x j

def draws [DecidableEq ι] (s : List α) (d : α) : List ι → List (ι → α)
  | [] => [fun _ => d]
  | i::l => s.flatMap fun a => (draws s d l).map fun x => setAt x i a

section
variable [DecidableEq ι] {i j : ι} {s : List α} {d : α} {l t : List ι}

theorem draws_cons (s : List α) (d : α) (i : ι) (l : List ι) (f : (ι → α) → Nat) :
    mass (draws s d (i::l)) f =
      mass s (fun a => mass (draws s d l) (fun x => f (setAt x i a))) := by
  simp only [draws,flatMap,map]

theorem draws_len (s : List α) (d : α) (l : List ι) :
    (draws s d l).length = s.length^l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [draws,List.length_flatMap,List.length_cons,Nat.pow_succ']
    simp only [List.length_map,ih,Cyclic.sum_const]

theorem draws_mem (s : List α) (d : α) (l : List ι)
    (f : ι → α) (a : ∀ i, f i ∈ s) : ∃ g ∈ draws s d l, ∀ i ∈ l, g i = f i := by
  induction l with
  | nil => exact ⟨_,.head _, by simp⟩
  | cons i l ih =>
    obtain ⟨g,hg,e⟩ := ih
    refine ⟨setAt g i (f i), List.mem_flatMap.mpr ⟨_,a i,List.mem_map.mpr ⟨_,hg,rfl⟩⟩,?_⟩
    intro j h
    by_cases k : j = i
    · simp [setAt,k]
    · simp [setAt,k,e j ((List.mem_cons.mp h).resolve_left k)]

theorem draws_full (s : List α) (d : α) (l : List ι)
    (a : ∀ x, x ∈ s) (b : ∀ i, i ∈ l) : ∀ f, f ∈ draws s d l := by
  intro f
  obtain ⟨g,hg,e⟩ := draws_mem s d l f (fun _ => a _)
  rw [← show g=f from funext fun i => e _ (b _)]
  exact hg

theorem draws_perm (s : List α) (d : α) (h : l.Perm t) (nd : l.Nodup)
    (f : (ι → α) → Nat) : mass (draws s d l) f = mass (draws s d t) f := by
  induction h generalizing f with
  | nil => rfl
  | cons i _ ih =>
    rw [draws_cons,draws_cons]
    exact congr fun _ _ => ih (List.nodup_cons.mp nd).2 _
  | swap a b t =>
    have n : b ≠ a := fun he => (List.nodup_cons.mp nd).1 (List.mem_cons.mpr (.inl he))
    simp only [draws_cons]
    rw [swap s s (fun v u =>
      mass (draws s d t) (fun x => f (setAt (setAt x a u) b v)))]
    apply congr
    intro u _
    apply congr
    intro v _
    apply congr
    intro x _
    apply congrArg
    funext i
    simp only [setAt]
    grind
  | trans h k e g => exact (e nd f).trans (g (h.nodup_iff.mp nd) f)

theorem two (s : List α) (d : α) (nd : l.Nodup)
    (hi : i ∈ l) (hj : j ∈ l) (h : i ≠ j) (f : α → α → Nat) :
    mass (draws s d l) (fun x => f (x i) (x j)) * s.length^2 =
      (draws s d l).length * mass s (fun a => mass s (f a)) := by
  have hp := List.perm_cons_erase hi
  have hd := hp.nodup_iff.mp nd
  have hq := List.perm_cons_erase ((nd.mem_erase_iff).mpr ⟨Ne.symm h,hj⟩)
  rw [draws_perm s d hp nd, draws_len, hp.length_eq]
  rw [draws_cons]
  have nh := (List.nodup_cons.mp hd).2
  simp only [setAt, ↓reduceIte, Ne.symm h, draws_perm s d hq nh,
    draws_cons, const, draws_len]
  rw [List.length_cons,hq.length_eq]
  simp only [List.length_cons,Nat.pow_succ,Nat.pow_zero,mul]
  grind

end

theorem thin (l : List ι) :
    ∃ t : List ι, t.Nodup ∧ t.length ≤ l.length ∧ (∀ i, i ∈ t ↔ i ∈ l) := by
  classical
  induction l with
  | nil => exact ⟨[], by simp⟩
  | cons i l ih =>
    obtain ⟨t,n,h,e⟩ := ih
    by_cases k : i ∈ t
    · refine ⟨t,n,by simp; omega,?_⟩
      intro j
      simp only [List.mem_cons,← e]
      grind
    · exact ⟨i::t,List.nodup_cons.mpr ⟨k,n⟩,Nat.succ_le_succ h,by simp [e]⟩

theorem extend {l t : List ι} (h : l.Nodup) (k : t.Nodup)
    (e : ∀ i ∈ t, i ∈ l) : ∃ v, l.Perm (t ++ v) := by
  classical
  induction t generalizing l with
  | nil => exact ⟨l,.refl _⟩
  | cons i t ih =>
    obtain ⟨ni,n⟩ := List.nodup_cons.mp k
    obtain ⟨v,p⟩ := ih (h.erase i) n (fun j hj =>
      h.mem_erase_iff.mpr ⟨fun eq => ni (eq ▸ hj), e _ (.tail _ hj)⟩)
    exact ⟨_,(List.perm_cons_erase (e _ (.head _))).trans (.cons i p)⟩

theorem nodup_le {l t : List ι} (h : t.Nodup) (e : ∀ i ∈ t, i ∈ l) :
    t.length ≤ l.length := by
  obtain ⟨s,n,le,m⟩ := thin l
  obtain ⟨v,p⟩ := extend n h (fun i hi => (m i).mpr (e i hi))
  rw [p.length_eq,List.length_append] at le
  omega

theorem fin_mem {n : Nat} (i : Fin n) : i ∈ List.finRange n := by
  have h : i.val < (List.finRange n).length := by simp
  exact List.mem_iff_getElem.mpr ⟨_,h, by ext; simp⟩

theorem fin_nd (n : Nat) : (List.finRange n).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_iff_getElem]
  intro i j hi hj lt e
  have := congrArg Fin.val e
  simp only [List.getElem_finRange] at this
  change i = j at this
  omega

theorem nd_map {f : α → β} (h : ∀ i j, f i = f j → i = j)
    {l : List α} (k : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨n,k⟩ := List.nodup_cons.mp k
    refine List.nodup_cons.mpr ⟨?_,ih k⟩
    intro e
    obtain ⟨j,hj,q⟩ := List.mem_map.mp e
    exact n (h j i q ▸ hj)

def pairs (l : List α) (s : List β) := l.flatMap fun a => s.map (a,·)

theorem pairs_len (l : List α) (s : List β) :
    (pairs l s).length = l.length*s.length := by
  simp only [pairs,List.length_flatMap,List.length_map,Cyclic.sum_const]

theorem pairs_mem {l : List α} {s : List β} {p : α × β} :
    p ∈ pairs l s ↔ p.1 ∈ l ∧ p.2 ∈ s := by
  obtain ⟨a,b⟩ := p
  simp [pairs]

theorem pairs_nd {l : List α} {s : List β} (h : l.Nodup) (k : s.Nodup) :
    (pairs l s).Nodup := by
  induction l with
  | nil => simp [pairs]
  | cons i l ih =>
    obtain ⟨n,h⟩ := List.nodup_cons.mp h
    refine List.nodup_append.mpr ⟨nd_map (fun _ _ e => (Prod.mk.inj e).2) k, ih h,?_⟩
    intro p hp q hq eq
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
    exact n (pairs_mem.mp (show (i,j) ∈ pairs l s by rw [eq]; exact hq)).1

theorem mass_pairs (l : List α) (s : List β) (f : α × β → Nat) :
    mass (pairs l s) f = mass l (fun i => mass s (fun j => f (i,j))) := by
  simp only [pairs,flatMap,map]

theorem bounded_len (l : List α) (k : Nat) :
    (boundedWords l k).length ≤ (l.length+1)^k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    simp only [boundedWords,List.length_cons,List.length_flatMap,List.length_map,Cyclic.sum_const]
    have h := Nat.mul_le_mul_left l.length ih
    have h' : 0 < (l.length+1)^k := Nat.pow_pos (by omega)
    rw [Nat.pow_succ',Nat.add_mul,Nat.one_mul]
    omega

section
variable [DecidableEq ι] {s : List α} {d : α} {l t : List ι}

theorem all_mass (s : List α) (d : α) (h : l.Nodup) (k : t.Nodup)
    (e : ∀ i ∈ t, i ∈ l) (P : α → Prop) :
    mass (draws s d l) (fun x => ind (∀ i ∈ t, P (x i))) * s.length^t.length =
      (draws s d l).length * (mass s (fun a => ind (P a)))^t.length := by
  induction t generalizing l with
  | nil => simp [ind,const]
  | cons i t ih =>
    obtain ⟨ni,n⟩ := List.nodup_cons.mp k
    have p := List.perm_cons_erase (e _ (.head _))
    have g := ih (h.erase i) n (fun j hj =>
      h.mem_erase_iff.mpr ⟨fun eq => ni (eq ▸ hj),e j (.tail _ hj)⟩)
    have eq (a : α) (x : ι → α) :
        (∀ j ∈ i::t, P (setAt x i a j)) ↔ P a ∧ (∀ j ∈ t, P (x j)) := by
      simp only [List.forall_mem_cons,setAt,↓reduceIte]
      grind
    rw [draws_perm s d p h,draws_cons,draws_len,p.length_eq,List.length_cons]
    simp only [eq,ind_mul,mul,mul',List.length_cons,Nat.pow_succ]
    rw [draws_len] at g
    grind

def product (l : List ι) (f : ι → Nat) : Nat := (l.map f).foldr (· * ·) 1

theorem weight_mass (s : List α) (d : α) (h : l.Nodup) (w : α → α → Nat) :
    mass (draws s d l) (fun x =>
        mass (draws s d l) (fun y => product l (fun i => w (x i) (y i)))) =
      (mass s (fun a => mass s (w a))) ^ l.length := by
  induction l with
  | nil => simp [draws,product,mass]
  | cons i l ih =>
    obtain ⟨ni,n⟩ := List.nodup_cons.mp h
    have eq (a b : α) (x y : ι → α) :
        product (i::l) (fun j => w (setAt x i a j) (setAt y i b j)) =
        w a b * product l (fun j => w (x j) (y j)) := by
      simp only [product,List.map_cons,List.foldr_cons,setAt,↓reduceIte]
      apply congrArg (w a b * ·)
      apply congrArg (List.foldr (· * ·) 1)
      exact List.map_congr_left fun j hj => by
        have ne : j ≠ i := fun he => ni (he ▸ hj)
        simp [ne]
    simp only [draws_cons,eq,mul,mul']
    simp only [ih n,List.length_cons,Nat.pow_succ']

end
end GSH.Count
