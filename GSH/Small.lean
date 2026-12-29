module

public import GSH.Counting

@[expose] public section

/-!
Finite cover bounds on arbitrary relations. The lists serve as witnesses,
so no library of finite sets is needed.
-/

set_option autoImplicit false
namespace GSH
open Count
variable {A B C : Type} {n m : Nat}

def Small (n : Nat) (X : A → Prop) := ∃ l : List A, l.length ≤ n ∧ ∀ a, X a → a ∈ l

namespace Small
variable {X Y : A → Prop} {Z : B → Prop}

theorem below (h : Small n X) (p : n ≤ m) (e : ∀ a, Y a → X a) : Small m Y := by
  obtain ⟨l,t,s⟩ := h
  exact ⟨l,Nat.le_trans t p,fun a u => s a (e a u)⟩

theorem smaller (h : Small n X) (e : ∀ a, Y a → X a) : Small n Y :=
  h.below (Nat.le_refl _) e

theorem weaken (h : Small n X) (p : n ≤ m) : Small m X :=
  h.below p (fun _ e => e)

theorem empty (e : ∀ a, ¬X a) : Small n X := ⟨[],Nat.zero_le _,fun a h => (e a h).elim⟩

theorem one (f : ∀ a b, X a → X b → a=b) : Small 1 X := by
  by_cases p : ∃ a, X a
  · obtain ⟨a,h⟩ := p
    exact ⟨[a],Nat.le_refl _,fun b p => by simp [f b a p h]⟩
  · exact empty fun a e => p ⟨a,e⟩

theorem image (h : Small n X) (g : A → B) :
    Small n (fun b => ∃ a, X a ∧ g a=b) := by
  obtain ⟨l,t,s⟩ := h
  refine ⟨l.map g,by simpa using t,?_⟩
  rintro b ⟨a,p,rfl⟩
  exact List.mem_map.mpr ⟨a,s a p,rfl⟩

theorem either (h : Small n X) (g : Small m Y) :
    Small (n+m) (fun a => X a ∨ Y a) := by
  obtain ⟨l,t,s⟩ := h
  obtain ⟨l',t',s'⟩ := g
  refine ⟨l++l',by rw [List.length_append]; omega,?_⟩
  exact fun a p => List.mem_append.mpr (p.imp (s a) (s' a))

theorem prod (h : Small n X) (g : Small m Z) :
    Small (n*m) (fun x : A × B => X x.1 ∧ Z x.2) := by
  obtain ⟨l,t,s⟩ := h
  obtain ⟨l',t',s'⟩ := g
  refine ⟨pairs l l',by rw [pairs_len]; exact Nat.mul_le_mul t t',?_⟩
  exact fun x p => pairs_mem.mpr ⟨s _ p.1,s' _ p.2⟩

theorem indices {F : A → B → Prop} (h : Small n X)
    (p : ∀ a, X a → Small m (F a)) :
    Small (n*m) (fun b => ∃ a, X a ∧ F a b) := by
  obtain ⟨l,t,s⟩ := h
  have aux (ll : List A) :
      Small (ll.length*m) (fun b => ∃ a ∈ ll, X a ∧ F a b) := by
    induction ll with
    | nil => exact empty (by simp)
    | cons a l ih =>
      have c : Small m (fun b => X a ∧ F a b) := by
        by_cases e : X a
        · exact (p a e).smaller fun b g => g.2
        · exact empty (by simp [e])
      rw [List.length_cons,Nat.succ_mul]
      refine (ih.either c).smaller ?_
      rintro b ⟨u,h,z⟩
      rcases List.mem_cons.mp h with rfl|r
      · exact .inr z
      · exact .inl ⟨_,r,z⟩
  refine (aux l).below (Nat.mul_le_mul_right _ t) ?_
  rintro b ⟨a,e,k⟩
  exact ⟨a,s a e,e,k⟩

/-- A code need only determine the output on the relation of
interest. There is no requirement that every code be usable. -/
theorem codes {R : A → B → Prop} (h : Small n X)
    (f : ∀ b, Z b → ∃ a, X a ∧ R a b)
    (det : ∀ a b c, X a → Z b → Z c → R a b → R a c → b=c) :
    Small n Z := by
  have e : ∀ a, X a → Small 1 (fun b => Z b ∧ R a b) :=
    fun a p => one (fun b c r s => det a b c p r.1 s.1 r.2 s.2)
  apply (indices h e).below (Nat.le_of_eq (Nat.mul_one _))
  intro b g
  obtain ⟨a,f,r⟩ := f b g
  exact ⟨a,f,g,r⟩

theorem bool : Small 2 (fun _ : Bool => True) :=
  ⟨[true,false],Nat.le_refl _,fun a _ => by cases a <;> simp⟩

theorem all (l : List A) (h : ∀ a, a ∈ l) : Small l.length (fun _ : A => True) :=
  ⟨l,Nat.le_refl _,fun a _ => h a⟩

end Small
end GSH
