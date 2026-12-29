module

public import GSH.Report
public import GSH.Codes

@[expose] public section

/-!
The split count table, its verification, and the bounded list of heavy
labels in §2.4. On a bit-one position the left knows the total on an
agreement. On a bit-zero position the right knows it.
-/

set_option autoImplicit false
namespace GSH.Signals
open Count
variable {C E : Type} {k l : Nat} {δ : Int}

noncomputable def hits (p : Pattern C l) (a : C) :=
  mass (List.finRange l) (fun j => ind (p j = some a))

def popular (p : Pattern C l) (a : C) := 2*l ≤ 9*hits p a

theorem unit {C : Type} {ls : List C} (h : ls.Nodup) (v : Option C) :
    mass ls (fun a => ind (v = some a)) ≤ 1 := by
  induction ls with
  | nil => simp [nil]
  | cons a ls ih =>
    obtain ⟨k,h⟩ := List.nodup_cons.mp h
    rw [cons]
    by_cases e : v = some a
    · have zero : mass ls (fun b => ind (v = some b)) = mass ls (fun _ => 0) := by
        apply Count.congr
        intro b hb
        exact no fun g => k (Option.some.inj (g.symm.trans e) ▸ hb)
      rw [yes e,zero,const]
      omega
    · rw [no e,Nat.zero_add]; exact ih h

theorem few (hl : 0 < l) (p : Pattern C l) {s : List C} (nd : s.Nodup)
    (h : ∀ i ∈ s, popular p i) : s.length ≤ 4 := by
  have a : s.length*(2*l) ≤ 9*mass s (hits p) := by
    rw [← const,← mul]
    exact mono h
  have b : mass s (hits p) ≤ l := by
    unfold hits
    rw [swap s _ (fun a j => ind (p j=some a))]
    have t := mono (l:=List.finRange l) (g:=fun _ => 1) (fun j _ => unit nd (p j))
    simpa only [const,Nat.mul_one,List.length_finRange] using t
  by_cases c : s.length ≤ 4
  · exact c
  · have := Nat.mul_le_mul_right (2*l) (show 5 ≤ s.length by omega)
    omega

theorem popular_list (hc : Listed C) (hl : 0 < l) (p : Pattern C l) :
    ∃ s : List C, s.length ≤ 4 ∧ ∀ a, popular p a → a ∈ s := by
  classical
  obtain ⟨o,oh⟩ := hc
  let vs := o.filter (fun a => decide (popular p a))
  obtain ⟨s,n,_,m⟩ := thin vs
  have v : ∀ a, a ∈ s ↔ popular p a := by simp [m,vs,oh]
  exact ⟨s,few hl p n (fun i hi => (v _).mp hi),fun i hi => (v _).mpr hi⟩

noncomputable def partialHits (p : Pattern C l) (x : Bits l) (e : Bool) (a : C) :=
  mass (List.finRange l) (fun j => ind (x j=e ∧ p j=some a))

theorem partial_le (p : Pattern C l) (x : Bits l) (e : Bool) (a : C) :
    partialHits p x e a < l+1 := by
  unfold partialHits
  have c := mono (l:=List.finRange l) (g:=fun _ => 1)
    (f:=fun j => ind (x j=e ∧ p j=some a))
    (fun j _ => by simp only [ind]; split <;> omega)
  rw [const,List.length_finRange] at c
  omega

noncomputable def want (p : Pattern C l) (x : Bits l) : Table C l :=
  fun a => ⟨_,partial_le p x true a⟩

theorem hits_split {p f g : Pattern C l} {x : Bits l}
    (hf : ∀ j, x j = true → f j = p j)
    (hg : ∀ j, x j = false → g j = p j)
    (a : C) : (want f x a).val + partialHits g x false a = hits p a := by
  simp only [want,partialHits,hits]
  rw [← add]
  apply Count.congr
  intro j _
  cases ej : x j
  · rw [no (p:=(false=true ∧ f j=some a)) (by simp),Nat.zero_add,hg j ej]; simp
  · rw [no (p:=(true=false ∧ g j=some a)) (by simp),Nat.add_zero,hf j ej]; simp

theorem want_eq {p f : Pattern C l} {x : Bits l}
    (hf : ∀ j, x j = true → f j = p j) : want f x=want p x := by
  funext a
  apply Fin.ext
  simp only [want,partialHits]
  apply Count.congr
  intro j _
  cases ej : x j
  · simp
  · simp [hf j ej]

theorem diff_implies {p : Pattern C l} {x y : Bits l} {a : C}
    (h : ∀ j, x j=false → y j=true → p j=some a)
    (d : 2*l ≤ 9*diff x y) : popular p a := by
  apply Nat.le_trans d
  apply Nat.mul_le_mul_left
  apply mono
  intro j _
  by_cases g : x j=false ∧ y j=true
  · simp only [yes g,yes (h j g.1 g.2),Nat.le_refl]
  · rw [no g]; exact Nat.zero_le _

theorem good_bit {x y : Bits l} (hl : 0 < l) (h : 2*l ≤ 9*diff x y) :
    ∃ j, x j=false ∧ y j=true := by
  apply Classical.byContradiction
  intro k
  have e : diff x y = mass (List.finRange l) (fun _ => 0) :=
    Count.congr fun j _ => no (fun p => k ⟨j,p⟩)
  rw [e,const] at h
  omega

structure Palette (C : Type) (δ : Int) where
  B : Int
  pos : 0 < B
  mark : C → Int
  digit : ∀ a, Digit B (mark a)
  sep : ∀ a b, Close B (δ+δ) (mark a) (mark b) → a=b

theorem palette (hc : Listed C) (hδ : 0 ≤ δ) : Nonempty (Palette C δ) := by
  obtain ⟨s,h⟩ := hc
  let rank := fun a => (List.mem_iff_getElem.mp (h a)).choose
  have rsmall (a : C) : rank a < s.length := (List.mem_iff_getElem.mp (h a)).choose_spec.choose
  have rinj {a b : C} (e : rank a=rank b) : a=b := by
    have f (c : C) : s[rank c]'(rsmall c) = c :=
      (List.mem_iff_getElem.mp (h c)).choose_spec.choose_spec
    exact (f a).symm.trans ((show s[rank a]'(rsmall a) = s[rank b]'(rsmall b) by simp [e]).trans (f b))
  let t := 10*(δ+1)
  let B := t*(s.length+1 : Int)
  let mark (a : C) := t*(rank a+1 : Int)
  have ht : 0 < t := by unfold t; omega
  have hB : 0 < B := Int.mul_pos ht (by omega)
  have ok (a : C) : Digit B (mark a) :=
    ⟨Int.le_of_lt (Int.mul_pos ht (by omega)),Int.mul_lt_mul_of_pos_left
      (by have := rsmall a; omega) ht⟩
  have far (a b : C) (l : rank b < rank a) : ¬ Close B (δ+δ) (mark a) (mark b) := by
    have q := Int.mul_le_mul_of_nonneg_left (show (rank b:Int)+1+1 ≤ (rank a:Int)+1 by omega)
      (Int.le_of_lt ht)
    have j := Int.mul_le_mul_of_nonneg_left (show (1:Int) ≤ (rank b:Int)+1 by omega)
      (Int.le_of_lt ht)
    have k := (ok a).2
    have b₁ : δ+δ < t := by unfold t; omega
    unfold mark at *
    intro c
    apply c.excluded <;> grind
  refine ⟨B,hB,mark,ok,?_⟩
  intro a b e
  apply rinj
  have h₁ : ¬rank b < rank a := fun l => far a b l e
  have h₂ : ¬rank a < rank b := fun l => far b a l e.symm
  omega

open Classical in
noncomputable def classify (M : Palette C δ) (v : Int) : Option C :=
  if h : ∃ a, Close M.B δ (M.mark a) v then some h.choose else none

theorem classify_eq (M : Palette C δ) {a : C} {v : Int} (h : Close M.B δ (M.mark a) v) :
    classify M v = some a := by
  unfold classify
  split
  next k => rw [M.sep _ _ (k.choose_spec.trans h.symm)]
  next k => exact False.elim (k ⟨_,h⟩)

def enough (π : C → E) (k : Nat) := ∀ (e : E) (s : List C), s.length ≤ k+6 →
  ∃ a, π a=e ∧ a ∉ s

theorem clones (E : Type) (k : Nat) : enough (@Prod.fst E (Fin (k+7))) k := by
  intro e s h
  let g : Fin (k+7) → E × Fin (k+7) := fun j => (e,j)
  let l := (List.finRange (k+7)).map g
  have n : l.Nodup := nd_map (fun _ _ h => (Prod.mk.inj h).2) (fin_nd _)
  apply Classical.byContradiction
  intro bad
  have sub : ∀ i ∈ l, i ∈ s := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact Classical.byContradiction fun q => bad ⟨_,rfl,q⟩
  have b := nodup_le n sub
  rw [show l.length=k+7 by simp [l]] at b
  omega

def entries : Answer C → List C
  | none => []
  | some (a,b) => [a,b]

theorem available {π : C → E} (hc : Listed C) (he : enough π k) (hl : 0 < l)
    (e : E) (p : Pattern C l) (a : Answer C) (js : List C) (hj : js.length ≤ k) :
    ∃ b, π b=e ∧ ¬ popular p b ∧ omits a b ∧ b ∉ js := by
  obtain ⟨s,hs,g⟩ := popular_list hc hl p
  have n : (entries a).length ≤ 2 := by cases a <;> simp [entries]
  obtain ⟨b,hb,u⟩ := he e (s ++ entries a ++ js) (by simp only [List.length_append]; omega)
  obtain ⟨⟨p₁,p₂⟩,p₃⟩ : (b ∉ s ∧ b ∉ entries a) ∧ b ∉ js := by simpa [and_assoc] using u
  refine ⟨b,hb,fun h => p₁ (g b h),?_,p₃⟩
  intro v
  exact ⟨fun q => p₂ (by simp [q,entries]),fun q => p₂ (by simp [q,entries])⟩

end GSH.Signals
