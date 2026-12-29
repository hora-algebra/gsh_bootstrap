module

public import GSH.Mixed.Core.Key

@[expose] public section

/-!
Literal local minima as markers. Translates are handled by
agreement on the corresponding blocks, with no ambient origin or
word length available to the window rule. A key admitting a short
period before its final letter has priority over every ordinary key.
-/
set_option autoImplicit false
namespace GSH.Sites
open scoped Classical

structure Coding (A : Type) where
  base : Nat
  positive : 0 < base
  digit : A → Nat
  small : ∀ a, digit a < base
  inj : ∀ {a b}, digit a = digit b → a=b

variable {s : Scale} {A : Type} {f h : Nat → A} {i j k n : Nat}
def Across (f : Nat → A) (i : Nat) (h : Nat → A) (j n : Nat) : Prop :=
  ∀ u, u<n → f (i+u)=h (j+u)

namespace Across
theorem symm (a : Across f i h j n) : Across h j f i n := fun _ b => (a _ b).symm

theorem less (a : Across f i h j n) (b : k ≤ n) : Across f i h j k :=
  fun _ c => a _ (by omega)

theorem part {m : Nat} (a : Across f i h j n) (b : k+m ≤ n) :
    Across f (i+k) h (j+k) m := by
  intro u hu
  rw [Nat.add_assoc,Nat.add_assoc]
  exact a _ (by omega)

theorem per {p : Nat} (a : Across f i h j n) (b : Per f i (i+n) p) :
    Per h j (j+n) p := by
  intro u lo hi
  have l := a (u-j) (by omega)
  have r := a (u-j+p) (by omega)
  have eq := b (i+(u-j)) (by omega) (by omega)
  rw [Nat.add_assoc] at eq
  rw [show j+(u-j)=u by omega] at l
  rw [show j+(u-j+p)=u+p by omega] at r
  exact r.symm.trans (eq.trans l)

theorem low (a : Across f i h j n) : Low s f i (i+n) ↔ Low s h j (j+n) := by
  constructor <;> rintro ⟨p,pos,cap,r⟩
  · exact ⟨p,pos,cap,a.per r⟩
  · exact ⟨p,pos,cap,a.symm.per r⟩

theorem key (a : Across f i h j (20*s.g)) : Key s f i ↔ Key s h j := not_congr a.low
end Across

namespace Coding
variable (C : Coding A)

def pack (f : Nat → A) : Nat → Nat → Nat
  | _,0 => 0
  | j,t+1 => C.digit (f j)+C.base*pack f (j+1) t

theorem short (f : Nat → A) (i n : Nat) : C.pack f i n < C.base^n := by
  induction n generalizing i with
  | zero => simp [pack]
  | succ n ih =>
    have x := Nat.mul_le_mul_left C.base (Nat.succ_le_of_lt (ih (i+1)))
    have := C.small (f i)
    rw [Nat.mul_succ,Nat.mul_comm C.base (C.base^n)] at x
    rw [pack,Nat.pow_succ]
    omega

theorem same : C.pack f i n = C.pack h j n ↔ Across f i h j n := by
  induction n generalizing i j with
  | zero => simp [pack,Across]
  | succ n ih =>
    rw [pack,pack]
    constructor
    · intro eq
      have r := congrArg (· % C.base) eq
      change (C.digit (f i)+C.base*_) % C.base = (C.digit (h j)+C.base*_) % C.base at r
      rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (C.small _),Nat.mod_eq_of_lt (C.small _)] at r
      rw [r] at eq
      have a := (@ih (i+1) (j+1)).mp (Nat.eq_of_mul_eq_mul_left C.positive (Nat.add_left_cancel eq))
      intro u hu
      cases u with
      | zero => exact C.inj r
      | succ u =>
        rw [show i+u.succ=i+1+u by omega,show j+u.succ=j+1+u by omega]
        exact a _ (by omega)
    · intro a
      have b := a 0 (by omega)
      have d := (@ih (i+1) (j+1)).mpr (a.part (by omega))
      simp only [Nat.add_zero] at b
      rw [b,d]
end Coding

namespace Minima

def high (s : Scale) (f : Nat → A) (i : Nat) : Prop :=
  Low s f i (i+(20*s.g-1))

noncomputable def score (s : Scale) (C : Coding A) (f : Nat → A) (i : Nat) : Nat :=
  if high s f i then 0 else C.pack f i (20*s.g)+1

def chosen (s : Scale) (C : Coding A) (f : Nat → A) (i : Nat) : Prop :=
  Key s f i ∧ ∀ j, i < j+s.g → j < i+s.g →
    Key s f j → score s C f i ≤ score s C f j

variable (C : Coding A)

theorem color (a : Across f i h j (20*s.g)) : score s C f i = score s C h j := by
  have e : high s f i ↔ high s h j := (a.less (show 20*s.g-1 ≤ 20*s.g by omega)).low
  unfold score
  rw [e,(C.same).mpr a]

theorem first (a : high s f i) : score s C f i = 0 := by
  rw [score,ite_eq_left a]

theorem top (a : Key s f i) (b : high s f i) : chosen s C f i :=
  ⟨a,fun _ _ _ _ => by rw [first C b]; omega⟩

theorem short (s : Scale) (f : Nat → A) (i : Nat) : score s C f i ≤ C.base^(20*s.g) := by
  have := C.short f i (20*s.g)
  unfold score
  split <;> omega

theorem priority_space (o : i < j) (ki : Key s f i)
    (a : high s f i) (b : high s f j) : i+s.g ≤ j := by
  by_cases enough : i+s.g ≤ j
  · exact enough
  obtain ⟨p,pp,lp,l⟩ := a
  obtain ⟨q,pq,lq,r⟩ := b
  have eq := extend pp pq (by omega) (by omega) (by omega) l r
  exfalso
  apply ki
  refine ⟨p,pp,lp,?_⟩
  intro u lo hi
  by_cases endp : u+p < i+(20*s.g-1)
  · exact l u lo endp
  rw [show u+p=i+(20*s.g-1) by omega,eq,show i+(20*s.g-1)-p=u by omega]

theorem ordinary_space (o : i < j) (ki : Key s f i)
    (eq : C.pack f i (20*s.g)=C.pack f j (20*s.g)) : i+s.g ≤ j := by
  by_cases enough : i+s.g ≤ j
  · exact enough
  have same := (C.same).mp eq
  exfalso
  apply ki
  refine ⟨j-i,by omega,by omega,?_⟩
  intro u lo hi
  have r := same (u-i) (by omega)
  rw [show i+(u-i)=u by omega,show j+(u-i)=u+(j-i) by omega] at r
  exact r.symm

theorem spacing (o : i < j) (a : chosen s C f i) (b : chosen s C f j) : i+s.g ≤ j := by
  by_cases enough : i+s.g ≤ j
  · exact enough
  have eq := Nat.le_antisymm (a.2 _ (by omega) (by omega) b.1) (b.2 _ (by omega) (by omega) a.1)
  unfold score at eq
  by_cases l : high s f i
  · by_cases r : high s f j
    · exact priority_space o a.1 l r
    · rw [ite_eq_left l,ite_eq_right r] at eq; omega
  · by_cases r : high s f j
    · rw [ite_eq_right l,ite_eq_left r] at eq; omega
    · rw [ite_eq_right l,ite_eq_right r] at eq
      exact ordinary_space C o a.1 (by omega)

/-- Strict descent over the finite collection of scores. -/
theorem descend {i : Nat} (a : Key s f i) :
    ∃ j, chosen s C f j ∧ i ≤ j+s.g*score s C f i ∧ j ≤ i+s.g*score s C f i := by
  by_cases selected : chosen s C f i
  · exact ⟨i,selected,by omega,by omega⟩
  obtain ⟨k,lo,hi,eligible,less⟩ : ∃ k, i < k+s.g ∧ k < i+s.g ∧
      Key s f k ∧ score s C f k < score s C f i := by
    apply Classical.byContradiction
    intro wrong
    apply selected
    refine ⟨a,fun k l r key => Nat.le_of_not_lt (fun bad => ?_)⟩
    exact wrong ⟨k,l,r,key,bad⟩
  obtain ⟨j,hj,_,_⟩ := descend eligible
  have wide := Nat.mul_le_mul_left s.g (Nat.succ_le_of_lt less)
  rw [Nat.mul_succ] at wide
  exact ⟨j,hj,by omega,by omega⟩
termination_by score s C f i

def span (s : Scale) (C : Coding A) := s.g*C.base^(20*s.g)

theorem dominate (a : Key s f i) :
    ∃ j, chosen s C f j ∧ i ≤ j+span s C ∧ j ≤ i+span s C := by
  obtain ⟨j,selected,_,_⟩ := descend C a
  have := Nat.mul_le_mul_left s.g (short C s f i)
  unfold span
  exact ⟨j,selected,by omega,by omega⟩

end Minima
end GSH.Sites
