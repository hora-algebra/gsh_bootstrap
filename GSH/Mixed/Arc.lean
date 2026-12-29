module

public import GSH.Mixed.Triangles

@[expose] public section

/-!
A test at two ordered letter coordinates. The original marks
are tape cuts, so they may contain arbitrarily many delimiter
steps even when the queried coordinates are equal.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider
open scoped Classical
noncomputable section
universe u v w
variable {α M D : Type} {d : Nat} {X : Sort u} {Y : Sort v} {Z : Sort w}

def Arc (f : Tape α M D d → Nat → Nat → X) :=
  Tri (fun x y z => f (x++y++z) (headAt x) (headAt (x++y)))

namespace Arc
variable {f : Tape α M D d → Nat → Nat → X}
variable {g : Tape α M D d → Nat → Nat → Y}
variable {p q : Tape α M D d → Nat → Nat → Prop}

theorem marks (h : Arc f) :
    Tri (fun x y z => f (x++y++z) (headAt x) (headAt (x++y))) := h

theorem map (h : Arc f) (k : X → Y) :
    Arc (fun t i j => k (f t i j)) := h.marks.map k

theorem two (h : Arc f) (v : Arc g) (k : X → Y → Z) :
    Arc (fun t i j => k (f t i j) (g t i j)) := h.marks.two v.marks k

theorem families {I : Type} (h : Listed I)
    {v : Tape α M D d → Nat → Nat → I → X}
    (k : ∀ i, Arc (fun t a b => v t a b i)) : Arc v :=
  Tri.families h (fun i => (k i).marks)

theorem split {t : Tape α M D d} {i j : Nat} (le : i≤j) (hi : j≤headAt t) :
    ∃ x y z, t=x++y++z ∧ headAt x=i ∧ headAt (x++y)=j := by
  obtain ⟨u,z,rfl,rfl⟩ := split_letters t j hi

  obtain ⟨x,y,rfl,rfl⟩ := split_letters u i le
  exact ⟨_,_,_,rfl,rfl,rfl⟩

theorem congr {g : Tape α M D d → Nat → Nat → X} (h : Arc f)
    (e : ∀ t i j, i≤j → j≤headAt t → f t i j=g t i j) :
    Arc g := h.marks.congr (fun x y z => e _ _ _ (by rw [head_advance];omega)
      (by rw [head_advance (x++y)];omega))

theorem iff (h : Arc p) (e : ∀ t i j, i≤j → j≤headAt t → (p t i j ↔ q t i j)) :
    Arc q := h.congr (fun t i j l r => propext (e t i j l r))

theorem left {f : Tape α M D d → Nat → X} (h : Probe f) :
    Arc (fun t i _ => f t i) := by
  apply (Tri.combineRight h.now).congr
  intro x y z
  rw [List.append_assoc];rfl

theorem right {f : Tape α M D d → Nat → X} (h : Probe f) :
    Arc (fun t _ j => f t j) := Tri.combineLeft h.now

theorem literal {f : Tape α M D d → X} (h : Observable f) :
    Arc (fun t _ _ => f t) := Tri.combineLeft (Bilateral.joined h)

theorem cap (k : Nat) :
    Arc (fun (_ : Tape α M D d) i j => min k (j-i)) := by
  apply (Tri.central (Observable.gap_cap k)).congr
  intro x y z
  dsimp only
  rw [head_advance,Nat.add_sub_cancel_left]
  rfl

theorem limit (k : Nat) :
    Arc (fun (_ : Tape α M D d) i j => i+k≤j) :=
  ((cap k).map (fun n => k≤n)).iff (fun _ _ _ a _ => by omega)

theorem delta (k : Nat) :
    Arc (fun (_ : Tape α M D d) i j => i+k=j) :=
  ((cap (k+1)).map (fun n => k=n)).iff (fun _ _ _ a _ => by omega)

theorem positive : Arc (fun (_ : Tape α M D d) i j => i<j) := limit 1

theorem between (h : Arc p) (v : Arc q) :
    Arc (fun t i j => ∃ k, i≤k ∧ k≤j ∧ p t i k ∧ q t k j) := by
  apply (h.marks.tail.two v.marks.head And).middle.congr
  intro x y z
  apply propext
  constructor
  · rintro ⟨a,b,rfl,before,after⟩
    rw [←List.append_assoc x a b]
    rw [←List.append_assoc (x++a)] at before
    exact ⟨headAt (x++a),by rw [head_advance];omega,
      by rw [head_advance (x++a)];omega,before,after⟩
  · rintro ⟨k,l,u,p,q⟩
    rw [head_advance] at u
    obtain ⟨a,b,rfl,t⟩ := split_letters y (k-headAt x) (by omega)
    have e : k=headAt (x++a) := by rw [head_advance];omega
    subst k
    refine ⟨a,b,rfl,?_,?_⟩
    · rw [←List.append_assoc (x++a),List.append_assoc x a b]; exact p
    · rw [List.append_assoc x a b];exact q

end Arc
end
end GSH.Mixed.Cold
