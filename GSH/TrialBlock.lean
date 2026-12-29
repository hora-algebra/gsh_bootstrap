module

public import GSH.Changes

@[expose] public section

/-!
Uniform success of one trial block. Prefix stops are handled all at once
by its first trial. Remaining stops are handled by disjoint later trials.
We group the stops into packets of 2*M, so a packet with index r can use
M*r independent trials. The geometric sum is a finite downward induction.
-/

set_option autoImplicit false
namespace GSH.Trial
open Count
variable {Z I C : Type} {D n M w a r : Nat}

def span (M w : Nat) := 2*(M*w+1)
def startCount (M : Nat) := 16*M
def factor (M : Nat) := 2*M^(2*(M*startCount M))

namespace Requests
variable (R : Requests Z I D) (z : Z) (c : C)

def atTrial (j : Nat) (i : I) : Prop := ∃ k, i ∈ R.cells z j k

theorem disjoint {j j' : Nat} (e : j+1<j') (i : I)
    (h : R.atTrial z j i) (h' : R.atTrial z j' i) : False := by
  obtain ⟨k,h⟩ := h
  obtain ⟨k',h'⟩ := h'
  exact R.apart z j k j' k' e i h h'

def good (c : C) (j k : Nat) (x : I → C) := ∀ i ∈ R.cells z j k, x i = c

theorem good_uses (j k : Nat) : Uses (R.good z c j k) (R.atTrial z j) := by
  intro x y e
  exact forall_congr' fun i => forall_congr' fun hi => by rw [e i ⟨k,hi⟩]

def success (c : C) (n M w a : Nat) (x : I → C) :=
  ∀ k, a ≤ k → k ≤ n → ∃ t, t ≤ M*w ∧ a+2*t ≤ k ∧ R.good z c (a+2*t) k x

def block (M w a : Nat) (i : I) := ∃ t, t ≤ M*w ∧ R.atTrial z (a+2*t) i

theorem success_uses (n M w a : Nat) :
    Uses (R.success z c n M w a) (R.block z M w a) := by
  intro x y e
  suffices h : ∀ t, t ≤ M*w → ∀ k, R.good z c (a+2*t) k x ↔ R.good z c (a+2*t) k y by
    unfold success
    constructor
    · intro accepts k lo hi
      obtain ⟨t, ht, before, good⟩ := accepts k lo hi
      exact ⟨t, ht, before, (h t ht k).mp good⟩
    · intro accepts k lo hi
      obtain ⟨t, ht, before, good⟩ := accepts k lo hi
      exact ⟨t, ht, before, (h t ht k).mpr good⟩
  exact fun t ht k => R.good_uses z c _ k x y (fun _ p => e _ ⟨t,ht,p⟩)

theorem block_sep {a b : Nat} (le : a+span M w ≤ b)
    (i : I) (u : R.block z M w a i) (v : R.block z M w b i) : False := by
  obtain ⟨t,h,g⟩ := u
  obtain ⟨s,_,g'⟩ := v
  unfold span at le
  exact R.disjoint z (by omega) i g g'

def localFail (c : C) (M w a k : Nat) (x : I → C) : Prop :=
  ∀ t, 0<t → t ≤ M*w → a+2*t ≤ k → ¬R.good z c (a+2*t) k x

def tailFail (c : C) (n M w a r : Nat) (x : I → C) : Prop :=
  ∃ k, a+2*(M*r) ≤ k ∧ k ≤ n ∧ R.localFail z c M w a k x

def later (M w a : Nat) (i : I) := ∃ t, 0<t ∧ t ≤ M*w ∧ R.atTrial z (a+2*t) i

theorem tail_uses (n M w a r : Nat) :
    Uses (R.tailFail z c n M w a r) (R.later z M w a) := by
  intro x y e
  suffices h : ∀ t, 0<t → t ≤ M*w → ∀ k,
      R.good z c (a+2*t) k x ↔ R.good z c (a+2*t) k y by
    unfold tailFail localFail
    constructor <;> rintro ⟨k,u,v,p⟩
    · exact ⟨k,u,v,fun t b d l => (not_congr (h t b d k)).mp (p t b d l)⟩
    · exact ⟨k,u,v,fun t b d l => (not_congr (h t b d k)).mpr (p t b d l)⟩
  exact fun t b d k => R.good_uses z c _ k x y (fun _ p => e _ ⟨t,b,d,p⟩)

def early (M a : Nat) : List I :=
  (List.range (2*(M*startCount M))).flatMap (fun k => R.cells z a (a+k))

theorem early_len (M a : Nat) : (R.early z M a).length ≤ 2*(M*startCount M)*D := by
  unfold early
  rw [List.length_flatMap]
  let l := List.range (2*(M*startCount M))
  have h := Count.mono (l:=l) (f:=fun k => (R.cells z a (a+k)).length) (g:=fun _ => D)
    (fun i _ => R.size z a (a+i))
  rw [const] at h
  exact Nat.le_trans h (by simp [l])

def first (c : C) (M a : Nat) (x : I → C) := ∀ i ∈ R.early z M a, x i=c

theorem first_uses (M a : Nat) : Uses (R.first z c M a) (R.atTrial z a) := by
  intro x y e
  exact forall_congr' fun i => forall_congr' fun hi => by
    obtain ⟨k,_,h⟩ := List.mem_flatMap.mp hi
    rw [e i ⟨_,h⟩]

theorem combine {x : I → C} (p : R.first z c M a x)
    (q : ¬R.tailFail z c n M w a (startCount M) x) :
    R.success z c n M w a x := by
  intro k ka kn
  by_cases h : k < a+2*(M*startCount M)
  · refine ⟨0,Nat.zero_le _,by omega,?_⟩
    simp only [Nat.mul_zero,Nat.add_zero]
    intro i hi
    exact p i (List.mem_flatMap.mpr ⟨k-a,List.mem_range.mpr (by omega),
      by rwa [Nat.add_sub_of_le ka]⟩)
  · apply Classical.byContradiction
    intro bad
    exact q ⟨k,by omega,kn,fun t _ ht l g => bad ⟨t,ht,l,g⟩⟩

end Requests

/-- A sample covering the coordinates needed through n. -/
structure Sample (R : Requests Z I D) (C : Type) (n : Nat) where
  colors : List C
  base : C
  alphabet : ∀ c, c ∈ colors
  coords : List I
  nd : coords.Nodup
  full : ∀ z j k, j ≤ n → k ≤ n → ∀ i ∈ R.cells z j k, i ∈ coords

namespace Sample
variable [DecidableEq I] {R : Requests Z I D} (U : Sample R C n)

def space := draws U.colors U.base U.coords

theorem positive : 0 < U.space.length := by
  rw [space,draws_len]
  exact Nat.pow_pos (List.length_pos_of_mem (U.alphabet U.base))

theorem good_count (z : Z) (c : C) (j k : Nat) (hj : j ≤ n) (hk : k ≤ n) :
    U.space.length ≤ U.colors.length^D * cnt U.space (R.good z c j k) :=
  prescribed U.colors U.base U.nd c (U.alphabet c) _ (U.full z j k hj hk) (R.size z j k)

theorem local_bound (z : Z) (c : C) (hM : M = U.colors.length^D)
    {k : Nat} (hk : k ≤ n) (rw' : r ≤ w) (b : a+2*(M*r) ≤ k) :
    2^r * cnt U.space (R.localFail z c M w a k) ≤ U.space.length := by
  let f (i : Nat) := a+2*(i+1)
  let l := List.range (M*r)
  have hm : 0 < M := hM ▸ Nat.pow_pos (List.length_pos_of_mem (U.alphabet U.base))
  have mw := Nat.mul_le_mul_left M rw'
  have subset (i : Nat) (hi : i ∈ l) : i+1 ≤ M*r := List.mem_range.mp hi
  have ok (i : Nat) (hi : i ∈ l) :
      U.space.length ≤ M * cnt U.space (R.good z c (f i) k) := by
    rw [hM]
    apply U.good_count _ _ _ k _ hk
    have := subset i hi
    unfold f
    omega
  have e := miss_blocks U.colors U.base U.coords U.positive hm
    (r:=l) List.nodup_range (fun i => R.good z c (f i) k)
    (fun i => R.atTrial z (f i)) (fun i _ => R.good_uses z c _ k)
    (fun i _ j _ ne p x y => by
      rcases Nat.lt_or_gt_of_ne ne with h|h
      · exact R.disjoint z (by unfold f; omega) p x y
      · exact R.disjoint z (by unfold f; omega) p y x)
    ok r List.length_range
  apply Nat.le_trans _ e
  apply Nat.mul_le_mul_left
  apply cnt_le
  intro x q i hi
  have := subset i hi
  exact q (i+1) (by omega) (by omega) (by omega)

end Sample
end GSH.Trial

namespace GSH.Trial.Sample
open Count
variable {Z I C : Type} {D n M w a r : Nat}
variable [DecidableEq I] {R : Requests Z I D} (U : Sample R C n)

theorem count_packet (z : Z) (c : C) (hM : M = U.colors.length^D)
    (rw' : r ≤ w) (lo len : Nat) :
    2^r * cnt U.space (fun x => ∃ k, lo ≤ k ∧ k < lo+len ∧ a+2*(M*r) ≤ k ∧ k ≤ n ∧
        R.localFail z c M w a k x) ≤ len * U.space.length := by
  let P (i : Nat) (x : I → C) := a+2*(M*r) ≤ lo+i ∧ lo+i ≤ n ∧ R.localFail z c M w a (lo+i) x
  let l := List.range len
  have b (i : Nat) (_ : i ∈ l) : 2^r * cnt U.space (P i) ≤ U.space.length := by
    by_cases h : a+2*(M*r) ≤ lo+i ∧ lo+i ≤ n
    · apply Nat.le_trans _ (U.local_bound z c hM h.2 rw' h.1)
      exact Nat.mul_le_mul_left _ (cnt_le fun x e => e.2.2)
    · have e : cnt U.space (P i) = 0 := by
        have f : ∀ x, ¬P i x := fun _ v => h ⟨v.1,v.2.1⟩
        simp [cnt,f,ind,const]
      simp [e]
  have t := Nat.le_trans (Nat.mul_le_mul_left _ (cnt_any U.space l P)) (bound b)
  rw [List.length_range] at t
  apply Nat.le_trans _ t
  apply Nat.mul_le_mul_left
  apply cnt_le
  rintro x ⟨k,kl,kh,p⟩
  exact ⟨k-lo,List.mem_range.mpr (by omega),by unfold P; rwa [Nat.add_sub_of_le kl]⟩

theorem tail_bound (z : Z) (c : C) (hM : M = U.colors.length^D)
    (d : Nat) (e : r+d=w) :
    2^w * cnt U.space (R.tailFail z c n M w a r) ≤
      (n+1+4*M*2^d)*U.space.length := by
  induction d generalizing r with
  | zero =>
    have q : r=w := by omega
    subst r
    have p := U.count_packet (a:=a) z c hM (Nat.le_refl w) 0 (n+1)
    apply Nat.le_trans _ (Nat.le_trans p (Nat.mul_le_mul_right _ (Nat.le_add_right _ (4*M*2^0))))
    apply Nat.mul_le_mul_left
    apply cnt_le
    rintro x ⟨k,h,b,f⟩
    exact ⟨k,by omega,by omega,h,b,f⟩
  | succ d ih =>
    have step := ih (r:=r+1) (by omega)
    let lo := a+2*(M*r)
    let E : (I → C) → Prop := fun x => ∃ k, lo ≤ k ∧ k < lo+2*M ∧ a+2*(M*r) ≤ k ∧
           k ≤ n ∧ R.localFail z c M w a k x
    have p : 2^r * cnt U.space E ≤ 2*M*U.space.length :=
      U.count_packet (a:=a) (w:=w) z c hM (by omega) lo (2*M)
    have q : 2^w * cnt U.space E ≤ 4*M*2^d*U.space.length := by
      have s := Nat.mul_le_mul_left (2^(d+1)) p
      rw [← Nat.mul_assoc,← Nat.pow_add,show d+1+r=w by omega,Nat.pow_succ] at s
      grind
    have sub : cnt U.space (R.tailFail z c n M w a r) ≤
          cnt U.space E + cnt U.space (R.tailFail z c n M w a (r+1)) := by
      apply cnt_two
      rintro x ⟨k,h,b,f⟩
      by_cases l : k < lo+2*M
      · exact Or.inl ⟨k,h,l,h,b,f⟩
      · have hh : lo+2*M ≤ k := Nat.le_of_not_gt l
        exact Or.inr ⟨k,by unfold lo at hh; rw [Nat.mul_succ]; omega,b,f⟩
    apply Nat.le_trans (Nat.mul_le_mul_left _ sub)
    rw [Nat.mul_add,Nat.pow_succ _ d]
    grind

theorem tail_half (z : Z) (c : C) (hM : M = U.colors.length^D)
    (ht : startCount M ≤ w) (hs : 4*(n+1) ≤ 2^w) :
    2 * cnt U.space (R.tailFail z c n M w a (startCount M)) ≤ U.space.length := by
  have e := U.tail_bound (a:=a) (w:=w) z c hM (r:=startCount M) (w-startCount M) (by omega)
  have t : 16*M ≤ 2^(startCount M) :=
    Nat.le_of_lt (Nat.lt_pow_self (by decide))
  have q := Nat.mul_le_mul_right (2^(w-startCount M)) t
  rw [← Nat.pow_add, Nat.add_sub_of_le ht] at q
  have p := Nat.mul_le_mul_right U.space.length q
  have b := Nat.mul_le_mul_right U.space.length hs
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (show 0<2 by decide) (n:=w))
  grind

theorem block_bound (z : Z) (c : C) (hM : M = U.colors.length^D)
    (ht : startCount M ≤ w) (hs : 4*(n+1) ≤ 2^w) (b : a+span M w ≤ n) :
    U.space.length ≤ factor M * cnt U.space (R.success z c n M w a) := by
  let T := R.tailFail z c n M w a (startCount M)
  let F := R.first z c M a
  have sub : ∀ i ∈ R.early z M a, i ∈ U.coords := by
    intro i hi
    obtain ⟨k,h,e⟩ := List.mem_flatMap.mp hi
    have k' := List.mem_range.mp h
    have le := Nat.mul_le_mul_left M ht
    unfold span at b
    exact U.full z a (a+k) (by omega) (by omega) i e
  have p : U.space.length ≤ M^(2*(M*startCount M))*cnt U.space F := by
    have m := prescribed U.colors U.base U.nd c (U.alphabet c) _ sub (R.early_len z M a)
    rw [Nat.mul_comm _ D,Nat.pow_mul,← hM] at m
    exact m
  have q : U.space.length ≤ 2*cnt U.space (fun x => ¬T x) := by
    have t : 2*cnt U.space T ≤ U.space.length := U.tail_half z c hM ht hs
    have u := cnt_split U.space T
    omega
  have eq : cnt U.space (fun x => F x ∧ ¬T x) * U.space.length =
      cnt U.space F * cnt U.space (fun x => ¬T x) := by
    apply independent U.colors U.base U.coords (R.first_uses z c M a)
      (R.tail_uses z c n M w a (startCount M)).neg
    rintro i h ⟨r,d,_,f⟩
    exact R.disjoint z (by omega) i h f
  have e := Nat.mul_le_mul p q
  have s : cnt U.space (fun x => F x ∧ ¬T x) ≤ cnt U.space (R.success z c n M w a) :=
    cnt_le fun _ p => R.combine z c p.1 p.2
  apply Nat.le_of_mul_le_mul_right _ U.positive
  have t := Nat.mul_le_mul_right U.space.length s
  rw [eq] at t
  have k := Nat.mul_le_mul_left (factor M) t
  unfold factor at *
  grind

end GSH.Trial.Sample
