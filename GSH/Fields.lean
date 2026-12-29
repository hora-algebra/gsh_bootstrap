module

public import GSH.BitPattern

@[expose] public section

/-!
Tag data before constructing any layer. A single ternary form of the
proposal for a label records absence, success or a named failed layer.
-/

set_option autoImplicit false
namespace GSH

theorem Listed.fin (n : Nat) : Listed (Fin n) := ⟨_, Count.fin_mem⟩

theorem Listed.opt {A : Type} (h : Listed A) : Listed (Option A) := by
  obtain ⟨s,h⟩ := h
  exact ⟨none :: s.map some, by intro i; cases i <;> simp [h]⟩

theorem Listed.sumType {A B : Type} (h : Listed A) (k : Listed B) :
    Listed (A ⊕ B) := by
  obtain ⟨s,h⟩ := h
  obtain ⟨t,k⟩ := k
  exact ⟨s.map Sum.inl ++ t.map Sum.inr, by intro i; cases i <;> simp [h,k]⟩

namespace Signals
open Count Count.Size
variable {A C D : Type} {m : Int} {l k : Nat}

abbrev PropList (C : Type) (l : Nat) := C → Option (Option (Fin l))

def present (u : PropList C l) (a : C) := u a ≠ none
def passing (u : PropList C l) (a : C) := u a = some none

def checks (u : PropList C l) (a : C) (j : Fin l) (S : Prop) :=
  (passing u a → S) ∧ (u a=some (some j) → ¬S)

theorem certified {u : PropList C l} {a : C} {S : Fin l → Prop}
    (h : ∀ j, checks u a j (S j)) :
    passing u a ↔ present u a ∧ ∀ j, S j := by
  constructor
  · intro e
    exact ⟨by unfold passing at e; simp [present,e],fun j => (h j).1 e⟩
  · rintro ⟨n,k⟩
    cases p : u a with
    | none => exact False.elim (n p)
    | some v =>
      cases v with
      | none => exact p
      | some j => exact False.elim ((h j).2 p (k j))

theorem propose (P : C → Prop) (S : C → Fin l → Prop) :
    ∃ u : PropList C l, (∀ a, present u a ↔ P a) ∧
      (∀ a j, checks u a j (S a j)) := by
  classical
  have per (a : C) : ∃ y : Option (Option (Fin l)), (y ≠ none ↔ P a) ∧
      ∀ j, (y=some none → S a j) ∧ (y=some (some j) → ¬S a j) := by
    by_cases p : P a
    · by_cases k : ∃ j, ¬S a j
      · obtain ⟨j,h⟩ := k
        exact ⟨some (some j),by simp [p], by
          intro i
          constructor
          · simp
          · intro e
            rw [← Option.some.inj (Option.some.inj e)]
            exact h⟩
      · exact ⟨some none, by simp [p], by
          intro i
          exact ⟨fun _ => Classical.byContradiction (fun g => k ⟨i,g⟩), by simp⟩⟩
    exact ⟨none,by simp [p],by simp⟩
  exact ⟨fun a => (per a).choose,fun a => (per a).choose_spec.1,
    fun a => (per a).choose_spec.2⟩

/-- Arbitrary choices at all labels give at most (l+2)^|C| proposals. -/
theorem field_list {cl : List C} (hc : ∀ i, i ∈ cl) {as : List A} (ha : ∀ i, i ∈ as)
    (l : Nat) : ∃ fs : List (A × PropList C l), fs.Nodup ∧ (∀ u, u ∈ fs) ∧
      fs.length ≤ as.length * (l+2)^cl.length := by
  classical
  let cs : List (Option (Option (Fin l))) :=
    none :: (none :: (List.finRange l).map some).map some
  have ts : ∀ b, b ∈ cs := by
    intro b
    match b with
    | none => simp [cs]
    | some none => simp [cs]
    | some (some i) => simp [cs,fin_mem]
  let ps := draws cs none cl
  obtain ⟨f,n,h,e⟩ := thin (pairs as ps)
  refine ⟨f,n,fun u => (e u).mpr (pairs_mem.mpr ⟨ha _,draws_full _ _ _ ts hc _⟩),?_⟩
  simpa [ps,pairs_len,draws_len,cs] using h

structure Tags (C A : Type) (k : Nat) where
  T : Type
  listed : Listed T
  l : Nat
  pos : 0 < l
  data : T → A
  prop : T → PropList C l
  bits : T → Bits l
  table : T → Table C l
  apart : ∀ {t u}, t ≠ u → 2*l ≤ 9*diff (bits t) (bits u)
  cover : ∀ (a : A) (g : PropList C l) (p : Pattern C l) (js : List (Fin l)),
    js.length ≤ k → ∃ t, data t=a ∧ prop t=g ∧
      table t=want p (bits t) ∧ (∀ j ∈ js, bits t j=false)

theorem make_tags (hc : Listed C) (ha : Listed A) (k : Nat) :
    Nonempty (Tags C A k) := by
  obtain ⟨cl,ec⟩ := hc
  obtain ⟨as,ea⟩ := ha
  let s := 2*cl.length+k
  let h := as.length
  let L := len (rep s h)
  have lp : 0 < L := len_pos (rep_pos _ _)
  obtain ⟨fl,fn,ef,fℓ⟩ := field_list ec ea L
  have size : fl.length ≤ 2^h*(L+1)^s := by
    have a : as.length ≤ 2^h := Nat.le_of_lt (Nat.lt_pow_self (by decide))
    have b : L+2 ≤ (L+1)^2 := by
      rw [Nat.pow_two]
      have e := Nat.mul_le_mul_right (L+1) (show 2 ≤ L+1 by omega)
      omega
    have c := Nat.pow_le_pow_left b cl.length
    rw [← Nat.pow_mul] at c
    exact Nat.le_trans fℓ (Nat.mul_le_mul a (Nat.le_trans c
      (Nat.pow_le_pow_right (by omega) (by unfold s; omega))))
  obtain ⟨book⟩ := codebook (s:=s) (h:=h) (k:=k) ec ef fn
    (by unfold s; omega) (by unfold s; omega) size want
  let T := Slot (A × PropList C L) L cl.length k
  have hf : Listed T := Listed.prod ⟨fl,ef⟩ (Listed.fin _)
  refine ⟨T,hf,L,lp,fun t => t.1.1,fun t => t.1.2,
          fun t => (book.val t).1,fun t => (book.val t).2,
          fun {t u} => book.apart t u,?_⟩
  intro a g p js hjs
  obtain ⟨i,hi,ht⟩ := book.cover (a,g) p js hjs
  exact ⟨((a,g),i),rfl,rfl,ht,hi⟩

/-- The primary label already includes the clone. -/
abbrev Data (C D : Type) (m : Int) := C × D × Fin m.toNat × Answer C

theorem data_listed (hc : Listed C) (hd : Listed D) (m : Int) : Listed (Data C D m) :=
  hc.prod (hd.prod ((Listed.fin _).prod (hc.prod hc).opt))

end Signals
end GSH
