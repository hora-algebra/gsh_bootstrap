module

public import GSH.Language

@[expose] public section

/-!
The local divisor used in the proof of Schützenberger's theorem.
The carrier is the intersection of the principal left and right ideals of c.
The multiplication sends (r c, c s) to r c s, with identity c.
-/

set_option autoImplicit false
namespace GSH.SF

variable {M A : Type}

/-- A monoid on a given carrier. Finiteness is supplied separately by `Listed`. -/
structure Monoid (M : Type) where
  one : M
  mul : M → M → M
  left : ∀ x, mul one x = x
  right : ∀ x, mul x one = x
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)

namespace Monoid

variable (D : Monoid M)

def pow (x : M) : Nat → M
  | 0 => D.one
  | n+1 => D.mul x (pow x n)

def Stable : Prop := ∀ x, ∃ n, D.pow x n = D.pow x (n+1)

/-- Homomorphisms from the free monoid on A. -/
structure Hom (A : Type) where
  read : Word A → M
  nil : read [] = D.one
  append : ∀ u v, read (u ++ v) = D.mul (read u) (read v)

def extend (f : A → M) : D.Hom A where
  read := List.foldr (fun a m => D.mul (f a) m) D.one
  nil := rfl
  append := by
    intro u v
    induction u with
    | nil => exact (D.left _).symm
    | cons a u ih => simp only [List.cons_append, List.foldr_cons, ih, D.assoc]

theorem extend_cons (f : A → M) (a : A) (w : Word A) :
    (D.extend f).read (a :: w) = D.mul (f a) ((D.extend f).read w) := rfl

theorem left_inverse (h : D.Stable) {r c : M} (e : D.mul r c = D.one) : c = D.one := by
  obtain ⟨n, hn⟩ := h c
  induction n with
  | zero => simpa only [pow, D.right] using hn.symm
  | succ n ih =>
    apply ih
    have t := congrArg (D.mul r) hn
    change D.mul r (D.mul c (D.pow c n)) = D.mul r (D.mul c (D.pow c (n+1))) at t
    rwa [← D.assoc, ← D.assoc r c, e, D.left, D.left] at t

def central (c x : M) : Prop := (∃ r, D.mul r c = x) ∧ (∃ s, D.mul c s = x)

abbrev Center (c : M) := {x : M // D.central c x}

variable (c : M)

noncomputable def before (x : D.Center c) : M := x.property.1.choose

theorem cross (x : D.Center c) : D.mul (D.before c x) c = x.val :=
  x.property.1.choose_spec

noncomputable def compose (x y : D.Center c) : D.Center c := by
  refine ⟨D.mul (D.before c x) y.val, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := y.property.1
    exact ⟨D.mul (D.before c x) t, by rw [D.assoc, ht]⟩
  · obtain ⟨s, hs⟩ := x.property.2
    obtain ⟨t, ht⟩ := y.property.2
    exact ⟨D.mul s t, by rw [← ht, ← D.assoc, ← D.assoc (D.before c x), hs, D.cross]⟩

theorem compose_left (x y : D.Center c) {r : M} (e : D.mul r c = x.val) :
    (D.compose c x y).val = D.mul r y.val := by
  obtain ⟨t, ht⟩ := y.property.2
  change D.mul (D.before c x) y.val = _
  rw [← ht, ← D.assoc, ← D.assoc r, D.cross, e]

theorem compose_right (x y : D.Center c) {t : M} (e : D.mul c t = y.val) :
    (D.compose c x y).val = D.mul x.val t := by
  change D.mul (D.before c x) y.val = _
  rw [← e, ← D.assoc, D.cross]

noncomputable def divisor : Monoid (D.Center c) where
  one := ⟨c, ⟨D.one, D.left c⟩, ⟨D.one, D.right c⟩⟩
  mul := D.compose c
  left := by
    intro x
    apply Subtype.ext
    exact (D.compose_left c _ x (D.left c)).trans (D.left x.val)
  right := by
    intro x
    apply Subtype.ext
    exact (D.compose_right c x _ (D.right c)).trans (D.right x.val)
  assoc := by
    intro x y z
    obtain ⟨r, hr⟩ := x.property.1
    obtain ⟨t, ht⟩ := z.property.2
    apply Subtype.ext
    rw [D.compose_right c _ z ht, D.compose_left c x _ hr, D.compose_left c x _ hr,
      D.compose_right c _ z ht, D.assoc]

theorem divisor_pow (x : D.Center c) {s : M} (hs : D.mul c s = x.val) (n : Nat) :
    ((D.divisor c).pow x n).val = D.mul c (D.pow s n) := by
  induction n with
  | zero => exact (D.right c).symm
  | succ n ih =>
    change (D.compose c x ((D.divisor c).pow x n)).val = D.mul c (D.mul s (D.pow s n))
    rw [D.compose_right c _ _ ih.symm, ← D.assoc, hs]

theorem divisor_stable (h : D.Stable) : (D.divisor c).Stable := by
  intro x
  obtain ⟨s, hs⟩ := x.property.2
  obtain ⟨n, hn⟩ := h s
  exact ⟨n, Subtype.ext (by rw [D.divisor_pow c x hs, D.divisor_pow c x hs, hn])⟩

def sandwich (x : M) : D.Center c :=
  ⟨D.mul (D.mul c x) c, ⟨D.mul c x, rfl⟩, ⟨D.mul x c, (D.assoc c x c).symm⟩⟩

noncomputable def localMap : (D.divisor c).Hom M := (D.divisor c).extend (D.sandwich c)

theorem local_cons (x : M) (w : Word M) :
    ((D.localMap c).read (x :: w)).val =
      D.mul (D.mul c x) ((D.localMap c).read w).val :=
  D.compose_left c (D.sandwich c x) ((D.localMap c).read w) rfl

end Monoid

theorem filtered_shorter {x : A} {l : List A} (hx : x ∈ l)
    {p : A → Bool} (hn : p x = false) : (l.filter p).length < l.length := by
  obtain ⟨u, v, e⟩ := List.mem_iff_append.mp hx
  rw [e, List.filter_append, List.filter_cons_of_neg (by simp [hn])]
  simp only [List.length_append, List.length_cons]
  have := List.length_filter_le p u
  have := List.length_filter_le p v
  omega

theorem Monoid.divisor_smaller (D : Monoid M) (h : D.Stable) {c : M} (hc : c ≠ D.one)
    {l : List M} (hl : ∀ x, x ∈ l) :
    ∃ t : List (D.Center c), t.length < l.length ∧ ∀ x, x ∈ t := by
  classical
  let p (x : M) := decide (D.central c x)
  have fail : p D.one = false := by
    apply decide_eq_false
    rintro ⟨⟨r, hr⟩, _⟩
    exact hc (D.left_inverse h hr)
  have keep : ∀ x ∈ l.filter p, D.central c x :=
    fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2
  refine ⟨(l.filter p).attachWith _ keep, ?_, ?_⟩
  · rw [List.length_attachWith]
    exact filtered_shorter (hl D.one) fail
  · intro x
    exact (List.mem_attachWith keep x).mpr
      (List.mem_filter.mpr ⟨hl _, decide_eq_true x.property⟩)

end GSH.SF
