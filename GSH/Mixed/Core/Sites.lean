module

public import GSH.Mixed.Core.Cost

@[expose] public section

/-!
Literal formula for the site chart in Chapter 13. The raw inputs
are the selected marker positions, ends already adjusted to their
centers, compulsory centers, and the scalar tile origin. The marker
and tile constructions are separate. There is no assumption that
any actual site or compulsory post is supplied on a non-site.
-/
set_option autoImplicit false
namespace GSH.Sites
open GSH.Recall
open scoped Classical

structure Scale where
  g : Nat
  R : Nat
  δ : Nat
  gap : 0 < g
  large : g ≤ R
  enough : 301*R ≤ δ

variable {s : Scale}

def place (s : Scale) (c : Nat) := c+s.δ+3*s.R

def replaces (s : Scale) (c x : Nat) : Prop :=
  c+s.δ ≤ x+2*s.R ∧ x ≤ c+s.δ+5*s.R

structure Raw (s : Scale) where
  stop : Nat
  signal : Nat → Prop
  center : Nat → Prop
  compulsory : Nat → Prop
  designated : ∀ i, compulsory i → center i
  scalar : Nat → Nat
  monotone : ∀ i j, i ≤ j → scalar i ≤ scalar j
  close : ∀ i, i ≤ scalar i+s.R ∧ scalar i ≤ i+s.R

namespace Raw
variable (T : Raw s)

def insert (x : Nat) : Prop := ∃ c, T.center c ∧ x = place s c
def base (x : Nat) : Prop := ∃ z, T.signal z ∧ x=z+s.δ+s.R
def caught (x : Nat) : Prop := ∃ c, T.center c ∧ replaces s c x
def site (x : Nat) : Prop := T.insert x ∨ T.base x ∧ ¬ T.caught x
def post (x : Nat) : Prop := ∃ c, T.compulsory c ∧ x=place s c

def theta (x : Nat) := T.scalar x+s.δ+300*s.R

theorem threshold (x : Nat) :
    x+s.δ+299*s.R ≤ T.theta x ∧ T.theta x ≤ x+2*s.δ := by
  have := T.close x
  have := s.enough
  unfold theta
  omega

noncomputable def line : Line where
  bound := T.stop
  site x := decide (T.site x)
  post x := decide (T.post x)
  marked := by
    intro x _ p
    apply decide_eq_true
    obtain ⟨c,h,e⟩ := of_decide_eq_true p
    exact Or.inl ⟨c,T.designated _ h,e⟩
  theta := T.theta
  mono := by
    intro i j o
    have := T.monotone _ _ o
    unfold theta; omega
  ahead := by
    intro i
    have := s.gap
    have := s.large
    have := (T.threshold i).1
    omega
  delay := 5*s.δ

theorem detected (x : Nat) : T.line.site x ↔ T.site x := by
  change decide (T.site x) = true ↔ _
  simp

theorem required (x : Nat) : T.line.post x ↔ T.post x := by
  change decide (T.post x) = true ↔ _
  simp

/-- The absence of ordinary signals and intervening centers before
a compulsory site is a certificate of its long pure final part.
The final 2R around the center are *not* required signal-free. -/
structure Valid : Prop where
  markers : ∀ x y, x < y → T.signal x → T.signal y → x+s.g ≤ y
  centers : ∀ x y, x < y → T.center x → T.center y → x+s.g ≤ y
  pure : ∀ z c, T.signal z → T.compulsory c →
    z+2*s.R < c → z+6*s.δ ≤ c
  clear : ∀ u c, T.center u → T.compulsory c → u < c → u+5*s.δ ≤ c

theorem spacing (valid : T.Valid) {x y : Nat} (o : x < y) (l : T.site x) (r : T.site y) :
    x+s.g ≤ y := by
  have := s.large
  rcases l with ⟨u,a,rfl⟩|⟨⟨z,a,rfl⟩,hx⟩ <;>
    rcases r with ⟨v,b,rfl⟩|⟨⟨w,b,rfl⟩,hy⟩ <;> unfold place at *
  · have := valid.centers u v (by omega) a b; omega
  · by_cases wide : u+s.δ+3*s.R+s.g ≤ w+s.δ+s.R
    · exact wide
    exact False.elim (hy ⟨u,a,by unfold replaces; omega⟩)
  · by_cases wide : z+s.δ+s.R+s.g ≤ v+s.δ+3*s.R
    · exact wide
    exact False.elim (hx ⟨v,b,by unfold replaces; omega⟩)
  · have := valid.markers z w (by omega) a b; omega

theorem void (valid : T.Valid) {x y : Nat} (o : x < y) (l : T.site x) (r : T.post y) :
    x+5*s.δ ≤ y := by
  obtain ⟨c,post,rfl⟩ := r
  rcases l with ⟨u,a,rfl⟩|⟨⟨z,h,rfl⟩,no⟩ <;> unfold place at *
  · have := valid.clear u c a post (by omega)
    omega
  · have before : z+2*s.R < c := by
      by_cases bound : z+2*s.R < c
      · exact bound
      exact False.elim (no ⟨c,T.designated c post,by unfold replaces; omega⟩)
    have := valid.pure z c h post before
    have := s.enough
    omega

theorem measured (valid : T.Valid) : T.line.Measured s.δ s.g := by
  refine ⟨s.gap,by have := s.large; have := s.enough; omega,rfl,
    fun x => (T.threshold x).2,?_,?_⟩
  · exact fun _ _ o _ a b => T.spacing valid o ((T.detected _).mp a) ((T.detected _).mp b)
  · exact fun _ _ o _ a b => T.void valid o ((T.detected _).mp a) ((T.required _).mp b)

section Shared
variable {T} {U : Raw s} {v p : Nat}

structure Tail (T U : Raw s) (v p : Nat) : Prop where
  enough : v+s.δ+3*s.R ≤ p
  stop : T.stop = U.stop
  signal : ∀ i, v+200*s.R ≤ i → i < T.stop → (T.signal i ↔ U.signal i)
  center : ∀ i, v+200*s.R ≤ i → i < T.stop → (T.center i ↔ U.center i)
  choice : ∀ x, p ≤ x → T.scalar x = U.scalar x
  posts : ∀ c, p < place s c → place s c < T.stop → (T.compulsory c ↔ U.compulsory c)

namespace Tail
variable (same : T.Tail U v p)
include same

theorem insert {x : Nat} (past : T.theta p ≤ x) (live : x < T.stop) :
    T.insert x ↔ U.insert x := by
  have := (T.threshold p).1
  have := same.enough
  constructor <;> rintro ⟨c,a,rfl⟩ <;> unfold place at *
  · exact ⟨c,(same.center _ (by omega) (by omega)).mp a,rfl⟩
  · exact ⟨c,(same.center _ (by omega) (by omega)).mpr a,rfl⟩

theorem base {x : Nat} (past : T.theta p ≤ x) (live : x < T.stop) :
    T.base x ↔ U.base x := by
  have := (T.threshold p).1
  have := same.enough
  constructor <;> rintro ⟨z,a,rfl⟩
  · exact ⟨z,(same.signal _ (by omega) (by omega)).mp a,rfl⟩
  · exact ⟨z,(same.signal _ (by omega) (by omega)).mpr a,rfl⟩

theorem caught {x : Nat} (past : T.theta p ≤ x) (live : x < T.stop) :
    T.caught x ↔ U.caught x := by
  have := (T.threshold p).1
  have := same.enough
  have := s.enough
  constructor <;> rintro ⟨c,a,h⟩ <;> unfold replaces at h
  · exact ⟨c,(same.center _ (by omega) (by omega)).mp a,h⟩
  · exact ⟨c,(same.center _ (by omega) (by omega)).mpr a,h⟩

theorem shared : T.line.Common U.line p := by
  refine ⟨same.stop,?_,?_,?_,rfl⟩
  · intro x h b
    apply Bool.eq_iff_iff.mpr
    rw [T.detected,U.detected]
    unfold Raw.site
    rw [same.insert h b,same.base h b,same.caught h b]
  · intro x h b
    apply Bool.eq_iff_iff.mpr
    rw [T.required,U.required]
    constructor <;> rintro ⟨c,hc,rfl⟩
    · exact ⟨c,(same.posts _ h b).mp hc,rfl⟩
    · exact ⟨c,(same.posts _ h b).mpr hc,rfl⟩
  · intro x h
    change T.theta x = U.theta x
    unfold theta; rw [same.choice x h]

end Tail
end Shared
end Raw
end GSH.Sites
