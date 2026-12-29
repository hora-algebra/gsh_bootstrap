module

public import GSH.Mixed.Split

@[expose] public section

/-!
Finite evaluation of arbitrarily many jumps over the marked word.
One instruction takes a nonempty prefix or terminates. Its tests
can inspect both sides of the chosen jump using the fixed scan C.
We keep the instantaneous prefix output and the residual questions
as separate components of the finite result when needed.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open scoped Classical
noncomputable section

structure Jump (A Q K V : Type) where
  C : Capsule A
  halt : Q → C.State → V → Prop
  move : Q → C.State → C.State → K → Q → Prop
  pay : K → V → V

namespace Jump
variable {A Q K V : Type} (J : Jump A Q K V)

inductive Runs : List A → Q → V → Prop
  | stop {x q v} : J.halt q (J.C.read x) v → Runs x q v
  | next {y z q r k v} : y≠[] → J.move q (J.C.read y) (J.C.read z) k r →
      Runs z r v → Runs (y++z) q (J.pay k v)

structure View where
  word : J.C.State
  cut : J.C.State → J.C.State → Q → V → Prop

def view (x : List A) : J.View where
  word := J.C.read x
  cut m n r w := ∃ y z : List A, x=y++z ∧ y≠[] ∧
    m=J.C.read y ∧ n=J.C.read z ∧ J.Runs z r w

def finish (e : J.View) (q : Q) (v : V) :=
  J.halt q e.word v ∨ ∃ m n k r w, e.cut m n r w ∧ J.move q m n k r ∧ J.pay k w=v

theorem finish_iff (x : List A) (q : Q) (v : V) :
    J.finish (J.view x) q v ↔ J.Runs x q v := by
  constructor
  · rintro (e|⟨_,_,k,r,w,⟨y,z,rfl,ny,rfl,rfl,rw⟩,move,rfl⟩)
    · exact .stop e
    exact .next ny move rw
  · intro h
    cases h with
    | stop e => exact .inl e
    | @next y z _ r k w ny move rw =>
      exact .inr ⟨_,_,k,r,w,⟨y,z,rfl,ny,rfl,rfl,rw⟩,move,rfl⟩

def prepend (a : A) (e : J.View) : J.View where
  word := J.C.add a e.word
  cut m n r w :=
    (m=J.C.add a J.C.nil ∧ n=e.word ∧ J.finish e r w) ∨
      ∃ u, m=J.C.add a u ∧ e.cut u n r w

theorem prepend_eq (a : A) (x : List A) :
    J.prepend a (J.view x)=J.view (a::x) := by
  have h : (J.prepend a (J.view x)).cut = (J.view (a::x)).cut := by
    funext m n r w
    apply propext
    change (_ ∧ _ ∧ J.finish (J.view x) r w ∨ ∃ u, m=J.C.add a u ∧
      (J.view x).cut u n r w) ↔ _
    rw [J.finish_iff]
    constructor
    · rintro (⟨rfl,rfl,ok⟩|⟨u,rfl,y,z,rfl,_,rfl,rfl,ok⟩)
      · exact ⟨[a],x,rfl,by simp,rfl,rfl,ok⟩
      · exact ⟨a::y,z,rfl,by simp,rfl,rfl,ok⟩
    · rintro ⟨y,z,t,ne,rfl,rfl,ok⟩
      cases y with
      | nil => contradiction
      | cons b y =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj t
        by_cases k : y=[]
        · subst y; exact .inl ⟨rfl,rfl,ok⟩
        exact .inr ⟨_,rfl,y,z,rfl,k,rfl,rfl,ok⟩
  exact congrArg (View.mk (J.C.read (a::x))) h

def machine (hq : Listed Q) (hv : Listed V) : Capsule A where
  State := J.View
  small := by
    have f := J.C.small
    apply Stages.listed_inj (f.prod (arrows f (arrows f (arrows hq (sets hv)))))
      (fun e => (e.word,e.cut))
    rintro ⟨_,_⟩ ⟨_,_⟩
    simp
  nil := J.view []
  add := J.prepend

theorem machine_eq (hq : Listed Q) (hv : Listed V) (x : List A) :
    (J.machine hq hv).read x=J.view x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [Capsule.read_cons,ih]
    exact J.prepend_eq a x

theorem observable (hq : Listed Q) (hv : Listed V) : Observable J.Runs := by
  refine ⟨J.machine hq hv,?_⟩
  intro x y e
  rw [J.machine_eq,J.machine_eq] at e
  funext q v
  apply propext
  rw [←J.finish_iff,←J.finish_iff y,e]

/-- Only local obligations on represented states. Data outside the
representation need not have a unique result or even a result. -/
structure Certified (S : Type) (rep : List A → Q → S → Prop) (value : S → V) : Prop where
  live : ∀ x q s, rep x q s →
    (∃ v, J.halt q (J.C.read x) v) ∨ ∃ y z k r,
      x=y++z ∧ y≠[] ∧ J.move q (J.C.read y) (J.C.read z) k r
  stop : ∀ x q s v, rep x q s → J.halt q (J.C.read x) v → value s=v
  next : ∀ y z q s k r, rep (y++z) q s → y≠[] →
    J.move q (J.C.read y) (J.C.read z) k r →
    ∃ t, rep z r t ∧ value s=J.pay k (value t)

namespace Certified
variable {J} {S : Type} {rep : List A → Q → S → Prop} {value : S → V}
  (h : J.Certified S rep value)
include h

theorem complete (x : List A) (q : Q) (s : S) (p : rep x q s) :
    J.Runs x q (value s) := by
  rcases h.live x q s p with ⟨v,r⟩|⟨y,z,k,r,rfl,ny,move⟩
  · rw [h.stop _ _ _ _ p r]
    exact .stop r
  obtain ⟨t,rt,e⟩ := h.next _ _ _ _ _ _ p ny move
  rw [e]
  exact .next ny move (complete z r t rt)
termination_by x.length
decreasing_by
  have eq : x=y++z := by assumption
  rw [eq,List.length_append]
  have : 0<y.length := by cases y with
    | nil => exact (ny rfl).elim
    | cons => exact Nat.zero_lt_succ _
  omega

theorem sound {x : List A} {q : Q} {v : V} (ok : J.Runs x q v) {s : S} (p : rep x q s) :
    value s=v := by
  induction ok generalizing s with
  | stop r => exact h.stop _ _ _ _ p r
  | next ny move _ ih =>
    obtain ⟨t,rt,e⟩ := h.next _ _ _ _ _ _ p ny move
    rw [e,ih rt]

theorem answers (hq : Listed Q) (hv : Listed V) :
    ∃ C : Capsule A, ∀ x y, C.read x=C.read y → ∀ q s t,
      rep x q s → rep y q t → value s=value t := by
  obtain ⟨C,r⟩ := J.observable hq hv
  refine ⟨C,?_⟩
  intro x y e q s t a b
  have v := h.complete x q s a
  rw [r e] at v
  exact (h.sound v b).symm

end Certified
end Jump
end
end GSH.Mixed.Cold
