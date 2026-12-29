module

public import GSH.Mix.Terminal
public import GSH.Mix.Shift

@[expose] public section

/-!
Pairwise scalar digit tests from §14.3. The set of positions to
test depends only on the candidate scalars, before seeing any bits
of the true origin's scalar.
-/

set_option autoImplicit false
namespace GSH.Mix.Distinguish
open GSH.Mix.Carry GSH.Mix.Period GSH.Mix.Shift

variable {A : Type} {P : A → Prop} {f : A → Nat → Int}
  {x y : A} {i j m n : Nat} {c : Clock}

def First (m : Nat) (f : A → Nat → Int) (x y : A) (i : Nat) :=
  i<m ∧ f x i≠f y i ∧ ∀ j, j<i → f x j=f y j

def Slot (m : Nat) (f : A → Nat → Int) (P : A → Prop) (i : Nat) :=
  ∃ x y, P x ∧ P y ∧ First m f x y i

theorem First.unique (a : First m f x y i) (b : First m f x y j) : i=j := by
  by_cases lt : i<j
  · exact False.elim (a.2.1 (b.2.2 i lt))
  by_cases gt : j<i
  · exact False.elim (b.2.1 (a.2.2 j gt))
  omega

theorem First.flip (a : First m f x y i) : First m f y x i :=
  ⟨a.1,a.2.1.symm,fun j h => (a.2.2 j h).symm⟩

theorem first (diff : val c (f x) m≠val c (f y) m) : ∃ i, First m f x y i := by
  induction m with
  | zero => exact False.elim (diff rfl)
  | succ m ih =>
    by_cases e : val c (f x) m=val c (f y) m
    · by_cases a : ∀ j, j<m → f x j=f y j
      · have last : f x m≠f y m := by
          intro eq
          apply diff
          rw [val,val,eq,e]
        exact ⟨m,by omega,last,a⟩
      · have some : ∃ j, j<m ∧ f x j ≠ f y j := by
          by_cases ex : ∃ j, j<m ∧ f x j ≠ f y j
          · exact ex
          · exact False.elim (a (fun j h =>
              Classical.byContradiction (fun q => ex ⟨j,h,q⟩)))
        obtain ⟨k,km,ne⟩ := some
        suffices ∀ k, k<m → f x k≠f y k → ∃ i, First (m+1) f x y i from
          this k km ne
        intro k
        induction k using Nat.strongRecOn with
        | ind k prev =>
          intro hk nd
          by_cases ex : ∃ j, j<k ∧ f x j ≠ f y j
          · obtain ⟨j,lt,bad⟩ := ex
            exact prev j lt (by omega) bad
          · exact ⟨k,by omega,nd,fun j h =>
              Classical.byContradiction (fun q => ex ⟨j,h,q⟩)⟩
    obtain ⟨k,h,a,b⟩ := ih e
    exact ⟨k,by omega,a,b⟩

def budget (n : Nat) := n*(n-1)/2

theorem increment (n : Nat) : budget (n+1)=budget n+n := by
  cases n with
  | zero => decide
  | succ k =>
    unfold budget
    simp only [Nat.add_sub_cancel,Nat.succ_mul,Nat.mul_succ]
    omega

theorem budget_mono (cap : m≤n) : budget m≤budget n := by
  unfold budget
  exact Nat.div_le_div_right (Nat.mul_le_mul cap (Nat.sub_le_sub_right cap 1))

theorem list_slots (m : Nat) (f : A → Nat → Int) (l : List A) :
    Small (Slot m f (fun x => x ∈ l)) (budget l.length) := by
  induction l with
  | nil => exact Small.empty (by simp [Slot])
  | cons x xs ih =>
    have link : Small (fun i => ∃ y, y ∈ xs ∧ First m f x y i) xs.length := by
      have each : ∀ y, y ∈ xs → Small (First m f x y) 1 :=
        fun _ _ => Small.unique (fun _ _ a b => a.unique b)
      simpa using Small.overList (r:=fun y i => First m f x y i) xs each
    rw [List.length_cons,increment]
    apply (ih.or link).implies
    rintro i ⟨u,v,hu,hv,diff⟩
    rcases List.mem_cons.mp hu with a | h
    · subst u
      rcases List.mem_cons.mp hv with b | g
      · subst v
        exact False.elim (diff.2.1 rfl)
      · exact Or.inr ⟨v,g,diff⟩
    · rcases List.mem_cons.mp hv with b | g
      · subst v
        exact Or.inr ⟨u,h,diff.flip⟩
      · exact Or.inl ⟨u,v,h,g,diff⟩

theorem slots (m : Nat) (f : A → Nat → Int) (cap : Small P n) :
    Small (Slot m f P) (budget n) := by
  obtain ⟨l,len,all⟩ := cap
  apply ((list_slots m f l).mono (budget_mono len)).implies
  rintro i ⟨u,v,a,b,h⟩
  exact ⟨u,v,all _ a,all _ b,h⟩


def Passes (m : Nat) (f : A → Nat → Int) (P : A → Prop) (trueDigits : Nat → Int)
    (x : A) := P x ∧ ∀ y, P y → ∀ i, First m f x y i → f x i=trueDigits i

theorem at_most_one (sep : ∀ x y, P x → P y → x≠y →
    val c (f x) m≠val c (f y) m) (read : Nat → Int) :
    Small (Passes m f P read) 1 := by
  apply Small.unique
  intro x y hx hy
  by_cases same : x=y
  · exact same
  obtain ⟨i,h⟩ := first (sep _ _ hx.1 hy.1 same)
  exact False.elim (h.2.1 ((hx.2 _ hy.1 _ h).trans (hy.2 _ hx.1 _ h.flip).symm))

theorem true_wins {read : Nat → Int}
    (sep : ∀ x y, P x → P y → x≠y → val c (f x) m≠val c (f y) m)
    (real : P x)
    (correct : ∀ i, Slot m f P i → read i=f x i) :
    ∀ y, Passes m f P read y ↔ y=x := by
  intro y
  constructor
  · intro accept
    by_cases eq : y=x
    · exact eq
    obtain ⟨i,h⟩ := first (sep _ _ accept.1 real eq)
    exact False.elim (h.2.1 ((accept.2 x real _ h).trans
      (correct i ⟨y,x,accept.1,real,h⟩)))
  · rintro rfl
    exact ⟨real,fun z hz i h => (correct i ⟨_,_,real,hz,h⟩).symm⟩

variable {D N q r J a : Int} {keep : Int → Prop} {strip : Int → Point D N}

theorem separated (pq : 3*D<q)
    (phase : ∀ x y, keep x → keep y → x%q=y%q)
    (place : ∀ x, keep x → (strip x).pos=x-J-a)
    (near : ∀ x, keep x → 50*((strip x).pos-r)<N*D ∧
      50*(r-(strip x).pos)<N*D)
    (grid : ∀ x y, keep x → keep y → (strip x).Aligned (strip y)) :
    ∀ x y, keep x → keep y → x≠y → (strip x).angle≠(strip y).angle := by
  intro x y hx hy ne
  have gap : y+3*D<x ∨ x+3*D<y := by
    by_cases far : y+3*D<x ∨ x+3*D<y
    · exact far
    exact False.elim (ne (band_unique (phase x y hx hy) (by omega)))
  have xp := place x hx
  have yp := place y hy
  have lx := near x hx
  have ly := near y hy
  exact Point.distinct (grid x y hx hy) (by omega) (by omega)

/-- The integer gap estimates and the canonical mixed-radix decoding
alone yield the tests. Agreement with the supplied true digits is
needed only on the bounded selected set. -/
theorem terminal {strip : Int → Point D (c.w m)}
    (size : Small keep n) (pq : 3*D<q)
    (phase : ∀ x y, keep x → keep y → x%q=y%q)
    (place : ∀ x, keep x → (strip x).pos=x-J-a)
    (near : ∀ x, keep x → 50*((strip x).pos-r)<c.w m*D ∧
      50*(r-(strip x).pos)<c.w m*D)
    (grid : ∀ x y, keep x → keep y → (strip x).Aligned (strip y)) :
    ∃ f : Int → Nat → Int,
      (∀ x, Canonical c (f x) m ∧ val c (f x) m=(strip x).angle) ∧
      Small (Slot m f keep) (budget n) ∧
      (∀ read, Small (Passes m f keep read) 1) ∧
      ∀ x read, keep x → (∀ i, Slot m f keep i → read i=f x i) →
        ∀ y, Passes m f keep read y ↔ y=x := by
  have all : ∀ x, ∃ f, Canonical c f m ∧ val c f m=(strip x).angle := by
    intro x
    exact c.decode (strip x).ok.angle.1 (strip x).ok.angle.2
  obtain ⟨f,eq⟩ := Classical.axiomOfChoice all
  have sep : ∀ x y, keep x → keep y → x≠y →
      val c (f x) m≠val c (f y) m := by
    intro x y hx hy diff
    rw [(eq x).2,(eq y).2]
    exact separated pq phase place near grid _ _ hx hy diff
  exact ⟨f,eq,slots _ _ size,at_most_one sep,fun _ _ => true_wins sep⟩

end GSH.Mix.Distinguish
