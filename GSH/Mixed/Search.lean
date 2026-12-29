module

public import GSH.Mixed.Retro

@[expose] public section

/-!
Locating a partial value, including when the type of values is empty.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold.Marked
open Geom Geom.Tape Avoider
open scoped Classical
noncomputable section
variable {α M D B : Type} {d : Nat}
  {p : Tape α M D d → Nat → Nat → Prop}
  {g : Tape α M D d → Nat → Nat → Option B}
  {r : Tape α M D d → Nat → Option B}

theorem search (a : Arc p) (b : Arc g)
    (h : ∀ t i y, i≤headAt t → (r t i=some y ↔
      ∃ j, i≤j ∧ j≤headAt t ∧ p t i j ∧ g t i j=some y)) :
    Marked r := by
  have q := a.two b (fun x y => x ∧ y≠none)
  have e : Marked (fun t i => (r t i).map some) := by
    apply dynamic q b
    intro t i y le
    cases y with
    | none =>
      constructor
      · intro k
        obtain ⟨u,_,m⟩ := Option.map_eq_some_iff.mp k
        contradiction
      · rintro ⟨_,_,_,⟨_,m⟩,n⟩
        contradiction
    | some y =>
      constructor
      · intro k
        obtain ⟨u,w,e⟩ := Option.map_eq_some_iff.mp k
        obtain rfl := Option.some.inj e
        obtain ⟨j,v,t,q,f⟩ := (h _ _ _ le).mp w
        exact ⟨j,v,t,⟨q,by rw [f];simp⟩,f⟩
      · rintro ⟨j,w,t,⟨q,_⟩,f⟩
        exact Option.map_eq_some_iff.mpr ⟨_,(h _ _ _ le).mpr ⟨j,w,t,q,f⟩,rfl⟩
  apply e.by_equal
  intro t i v j _ _ eq
  cases h : r t i <;> cases k : r v j <;> simp [h,k] at eq ⊢
  exact eq

end
end GSH.Mixed.Cold.Marked
