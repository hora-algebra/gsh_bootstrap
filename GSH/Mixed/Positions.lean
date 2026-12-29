module

public import GSH.Mixed.Across

@[expose] public section

/-!
A regular relation on ordered *symbol* cuts. In contrast to a
relation on retained letters, all zero-width operations are
distinguishable and each has its own position. Quantification
over intermediate and later cuts uses a finite monoid only.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
universe u v w
variable {A : Type} {X : Sort u} {Y : Sort v} {Z : Sort w}


def Pos (f : List A → Nat → X) := Bilateral (fun x y => f (x++y) x.length)
def Span (f : List A → Nat → Nat → X) :=
  Tri (fun x y z => f (x++y++z) x.length (x++y).length)

namespace Pos
variable {f : List A → Nat → X} {g : List A → Nat → Y}
  {p q : List A → Nat → Prop}

theorem raw (h : Pos f) : Bilateral (fun x y => f (x++y) x.length) := h

theorem two (h : Pos f) (k : Pos g) (a : X → Y → Z) :
    Pos (fun t i => a (f t i) (g t i)) := h.raw.two k.raw a

theorem map (h : Pos f) (k : X → Y) :
    Pos (fun t i => k (f t i)) := h.raw.map k

theorem by_equal (h : Pos f)
    (e : ∀ t i v j, i≤t.length → j≤v.length → f t i=f v j → g t i=g v j) :
    Pos g :=
  h.raw.by_equal (fun _ _ _ _ => e _ _ _ _ (by simp) (by simp))

theorem congr {g : List A → Nat → X} (h : Pos f)
    (e : ∀ t i, i≤t.length → f t i=g t i) : Pos g :=
  h.by_equal (fun t i v j l r s => (e t i l).symm.trans (s.trans (e v j r)))

theorem iff (h : Pos p) (e : ∀ t i, i≤t.length → (p t i ↔ q t i)) :
    Pos q := h.congr (fun t i k => propext (e t i k))

theorem left (h : Pos f) : Span (fun t i _ => f t i) := by
  apply (Tri.combineRight h.raw).congr
  intro x y z
  rw [List.append_assoc]

theorem right (h : Pos f) : Span (fun t _ j => f t j) := Tri.combineLeft h.raw

theorem word {f : List A → X} (h : Observable f) : Pos (fun t _ => f t) :=
  Bilateral.joined h

theorem fixed (v : X) : Pos (fun (_ : List A) _ => v) := word (Observable.fixed _)

end Pos

namespace Span
variable {f : List A → Nat → Nat → X} {g : List A → Nat → Nat → Y}
  {p q : List A → Nat → Nat → Prop}

theorem raw (h : Span f) :
    Tri (fun x y z => f (x++y++z) x.length (x++y).length) := h

theorem two (h : Span f) (k : Span g) (a : X → Y → Z) :
    Span (fun t i j => a (f t i j) (g t i j)) := h.raw.two k.raw a

theorem map (h : Span f) (k : X → Y) :
    Span (fun t i j => k (f t i j)) := h.raw.map k

theorem by_equal (h : Span f)
    (e : ∀ t i j v a b, i≤j → j≤t.length → a≤b → b≤v.length → f t i j=f v a b → g t i j=g v a b) :
    Span g :=
  h.raw.by_equal (fun _ _ _ _ _ _ => e _ _ _ _ _ _ (by simp) (by simp)
    (by simp) (by simp))

theorem congr {g : List A → Nat → Nat → X} (h : Span f)
    (e : ∀ t i j, i≤j → j≤t.length → f t i j=g t i j) : Span g :=
  h.by_equal (fun t i j v a b l r u d s => (e t i j l r).symm.trans (s.trans (e v a b u d)))

theorem iff (h : Span p) (e : ∀ t i j, i≤j → j≤t.length → (p t i j ↔ q t i j)) :
    Span q := h.congr (fun t i j k l => propext (e t i j k l))

theorem initial (h : Span f) : Pos (fun t j => f t 0 j) := by
  obtain ⟨C,v⟩ := h
  refine ⟨C,?_⟩
  intro a b c d x y
  exact v (a:=[]) (x:=[]) rfl x y

theorem finalAt (h : Span f) : Pos (fun t i => f t i t.length) := by
  obtain ⟨C,v⟩ := h
  refine ⟨C,?_⟩
  intro a b c d x y
  simpa only [List.append_nil] using (v (c:=[]) (z:=[]) x y rfl)

theorem same (h : Span f) : Pos (fun t i => f t i i) := by
  unfold Pos
  simpa only [List.append_nil] using h.raw.unpair

theorem cap (k : Nat) :
    Span (fun (_ : List A) i j => min k (j-i)) := by
  apply (Tri.central (Observable.cap k)).congr
  intro x y z
  simp only [List.length_append,Nat.add_sub_cancel_left]

theorem positive : Span (fun (_ : List A) i j => i<j) :=
  ((cap 1).map (·=1)).iff (fun _ _ _ _ _ => by omega)

theorem equal : Span (fun (_ : List A) i j => i=j) :=
  (positive.map Not).iff (fun _ _ _ _ _ => by omega)

theorem split (x : List A) (k : Nat) (le : k≤x.length) :
    ∃ y z, x=y++z ∧ y.length=k :=
  ⟨_,_,(List.take_append_drop k x).symm,by rw [List.length_take,Nat.min_eq_left le]⟩

theorem between (h : Span p) (v : Span q) :
    Span (fun t i j => ∃ k, i≤k ∧ k≤j ∧ p t i k ∧ q t k j) := by
  apply (h.raw.tail.two v.raw.head And).middle.congr
  intro x y z
  apply propext
  constructor
  · rintro ⟨a,b,rfl,before,after⟩
    rw [←List.append_assoc x a b]
    rw [←List.append_assoc (x++a)] at before
    exact ⟨(x++a).length,by simp,by simp,before,after⟩
  · rintro ⟨k,l,u,p,q⟩
    rw [List.length_append] at u
    obtain ⟨a,b,rfl,t⟩ := split y (k-x.length) (by omega)
    have e : k=(x++a).length := by rw [List.length_append];omega
    subst k
    refine ⟨a,b,rfl,?_,?_⟩
    · rw [←List.append_assoc (x++a),List.append_assoc x a b]; exact p
    · rw [List.append_assoc x a b];exact q

theorem beyond (h : Span p) (v : Span q) :
    Span (fun t i j => ∃ k, j≤k ∧ k≤t.length ∧ p t i k ∧ q t j k) := by
  apply (h.raw.interior.two v.raw.head And).right.congr
  intro x y z
  apply propext
  constructor
  · rintro ⟨a,b,rfl,before,after⟩
    rw [←List.append_assoc (x++y)]
    rw [←List.append_assoc x] at before
    exact ⟨(x++y++a).length,by simp,by simp,before,after⟩
  · rintro ⟨k,l,u,p,q⟩
    rw [List.length_append] at u
    obtain ⟨a,b,rfl,t⟩ := split z (k-(x++y).length) (by omega)
    have e : k=(x++y++a).length := by rw [List.length_append];omega
    subst k
    refine ⟨a,b,rfl,?_,?_⟩
    · rw [←List.append_assoc x,List.append_assoc (x++y)]; exact p
    · rw [List.append_assoc (x++y)];exact q

theorem earlier (h : Span p) (v : Span q) :
    Span (fun t i j => ∃ k, k≤i ∧ p t k i ∧ q t k j) := by
  apply (h.raw.tail.two v.raw.interior And).left.congr
  intro x y z
  apply propext
  constructor
  · rintro ⟨a,b,rfl,before,after⟩
    rw [←List.append_assoc (a++b)] at before
    rw [←List.append_assoc a b y] at after
    exact ⟨a.length,by simp,before,after⟩
  · rintro ⟨k,l,p,q⟩
    obtain ⟨a,b,rfl,e⟩ := split x k l
    subst k
    refine ⟨a,b,rfl,?_,?_⟩
    · rw [←List.append_assoc (a++b)]; exact p
    · rw [←List.append_assoc a b y];exact q

theorem before (h : Span p) : Pos (fun t i => ∃ k, k≤i ∧ p t k i) :=
  (h.earlier h).same.iff (fun _ _ _ => by simp)

theorem after (h : Span p) : Pos (fun t i => ∃ k, i≤k ∧ k≤t.length ∧ p t i k) :=
  (h.beyond h).same.iff (fun _ _ _ => by simp)

end Span
end
end GSH.Mixed.Cold
