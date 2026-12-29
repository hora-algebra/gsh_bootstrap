module

public import GSH.Addresses.Mask

@[expose] public section

/-!
Use one coordinate for each assignment of 14 equally spaced
phases to all possible names. For any selected independent
family of 14 failed addresses there is a coordinate assigning
all 14 phases there and zero on their outgoing neighbors.
No bound on the number of coordinates is required.
-/
set_option autoImplicit false
namespace GSH.Addresses
noncomputable section
open Classical Mix
variable {I : Type} {l : List I} {k : Nat} {x y : I}
open Carry
variable {a b h r z w u v : Int}


abbrev Place (I : Type) := I → Fin 14
abbrev Block (I : Type) := Place I → Int

def loc (h : Int) (x : I) (f : Place I) := (f x).val*h
def other (h : Int) (f : Place I) (m : Option I) :=
  match m with
  | some x => loc h x f
  | none => 0

def Failure (h r : Int) (g : Block I) (x : I) :=
  ∃ m : Option I, m≠some x ∧ ∀ f : Place I, Dplus h r (g f - loc h x f + other h f m)

theorem amount (pos : 0<h) (x : I) (f : Place I) : 0≤loc h x f ∧ loc h x f<14*h :=
  ⟨Int.mul_nonneg (by omega) (Int.le_of_lt pos),
    Int.mul_lt_mul_of_pos_right (by omega) pos⟩

namespace Family
variable {arc : I → I → Prop}
variable (d : Family arc l 14)

def choice : Place I := fun x =>
  if e : ∃ i, d.vertex i=x then choose e else 0

theorem localize (i) : d.choice (d.vertex i)=i := by
  unfold choice
  rw [dite_eq_left (show ∃ j, d.vertex j=d.vertex i from ⟨i,rfl⟩)]
  exact d.distinct _ _ (choose_spec (show ∃ j, d.vertex j=d.vertex i from ⟨i,rfl⟩))

theorem external (j : Fin 14) (a : arc (d.vertex j) x) : d.choice x=0 := by
  unfold choice
  refine dite_eq_right ?_
  rintro ⟨k,rfl⟩
  exact d.separate _ _ a

end Family

theorem sparse (pos : 0≤r) (size : 2*r<h) (g : Block I) :
    Mix.Small (Failure h r g) 41 := by
  apply Mix.Small.build
  intro l nd all
  by_cases wide : 3*14≤l.length
  · have ex (x : I) : ∃ m : Option I, m≠some x ∧
        (x ∈ l → ∀ f, Dplus h r (g f-loc h x f+other h f m)) := by
      by_cases e : x ∈ l
      · obtain ⟨m,b,a⟩ := all x e
        exact ⟨m,b,fun _ => a⟩
      · exact ⟨none,by simp,fun a => False.elim (e a)⟩
    obtain ⟨f,w⟩ := axiomOfChoice ex
    have s : Sparse (fun x y => f x=some y) :=
      ⟨fun x => (w x).1,fun _ =>
        Mix.Small.unique (fun _ _ a b => Option.some.inj (a.symm.trans b))⟩
    obtain ⟨d⟩ := s.extract nd wide
    obtain ⟨i,e⟩ := blind pos size (g d.choice)
    have a := (w _).2 (d.inside i) d.choice
    have n : other h d.choice (f (d.vertex i))=0 := by
      cases b : f (d.vertex i) with
      | none => rfl
      | some y =>
        have z := d.external (x:=y) i b
        rw [other,loc,z]
        exact Int.zero_mul _
    rw [n,Int.add_zero,loc,d.localize] at a
    exact False.elim (e a)
  · omega

end
end GSH.Addresses

