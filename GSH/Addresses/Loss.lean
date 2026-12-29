module

public import GSH.Addresses.Book

@[expose] public section

/-!
The right tests exactly the three clauses of (16.8).
Allow any other name in the last clause. This strengthens
the supplied veto and still loses at most 41 names per vector.
-/
set_option autoImplicit false
namespace GSH.Addresses
noncomputable section
open Classical Mix
variable {I : Type} {l : List I} {k : Nat} {x y : I}
open Carry
variable {a b h r z w u v : Int}


def reject (h r : Int) (g : Block I) (x : I) :=
  (∀ f, Dplus h r (g f)) ∨ (∀ f, Vplus h r (g f)) ∨
    ∃ y, y≠x ∧ ∀ f, Vplus h r (g f+loc h y f)

theorem fails {g : Block I}
    (e : reject h r (fun f => g f-loc h x f) x) : Failure h r g x := by
  rcases e with q | q | ⟨j,hj,a⟩
  · exact ⟨none,by simp,fun f => by rw [other,Int.add_zero];exact q f⟩
  · exact ⟨none,by simp,fun f => by rw [other,Int.add_zero];exact includeV (q f)⟩
  · exact ⟨some j,fun h => hj (Option.some.inj h),fun f => includeV (a f)⟩

theorem losses (pos : 0≤r) (size : 2*r<h) (g : Block I) :
    Mix.Small (fun x => reject h r (fun f => g f-loc h x f) x) 41 :=
  (sparse pos size g).implies (fun _ d => fails d)

theorem translate {g : Block I} {Z : Block I} (eq : ∀ f, Z f+loc h x f=g f)
    (e : reject h r Z x) : Failure h r g x := by
  have t : Z=fun f => g f-loc h x f := by
    funext f
    rw [←eq f];omega
  exact fails (t ▸ e)

theorem family {J : Type} {P : J → Prop} {k : Nat}
    (pos : 0≤r) (size : 2*r<h) (a : Mix.Small P k) (g : J → Block I) :
    Mix.Small (fun x => ∃ i, P i ∧ Failure h r (g i) x) (k*41) :=
  a.bind (fun _ _ => sparse pos size _)

theorem ordinary {g u : Block I} (active : ∀ f, U h (u f))
    (visit : ∀ f, Vplus h r (g f+u f)) (x : I) : reject h r g x :=
  .inl (fun f => ⟨u f,active f,visit f⟩)

theorem positive {g : Block I} (visit : ∀ f, Vplus h r (g f)) (x : I) : reject h r g x :=
  .inr (.inl visit)

theorem inner {g : Block I} (visit : ∀ f, Vplus h r (g f+loc h y f))
    (e : ¬reject h r g x) : y=x :=
  byContradiction (fun n => e (.inr (.inr ⟨y,n,visit⟩)))

end
end GSH.Addresses

