module

public import GSH.Mix.External

@[expose] public section

/-!
The standard product neighborhoods have bounded size independent of
the later address digits. The same argument applies to any subset of
that box.
-/

set_option autoImplicit false
namespace GSH.Mix.External
open GSH.Mix.Carry GSH.Mix.Patterns

variable {Λ I : Type} {δ : Int}

structure Box (Λ I : Type) where
  coord : Λ → I → Int
  inject : ∀ x y, (∀ i, coord x i=coord y i) → x=y

namespace Box
variable (b : Box Λ I) {m : I → Int} {n : Nat}

def inside (m : I → Int) := ∀ x i, 0≤b.coord x i ∧ b.coord x i < m i

def near (m : I → Int) (δ : Int) (x y : Λ) :=
  ∀ i, Close (m i) (b.coord x i) (b.coord y i) δ

theorem spread (δ : Int) : Small (fun z : Int => -δ≤z ∧ z≤δ) (2*δ+1).toNat := by
  have u : Small (fun i : Nat => i<(2*δ+1).toNat) (2*δ+1).toNat :=
    ⟨List.range _,by simp,fun _ h => List.mem_range.mpr h⟩
  exact u.inverse (fun z => (z+δ).toNat) (fun _ h => by omega)
    (fun _ _ a b eq => by omega)

theorem width (h : b.inside m) (l : List I) (all : ∀ i, i ∈ l)
    (x : Λ) (δ : Int) : Small (b.near m δ x) ((2*δ+1).toNat ^ l.length) := by
  have reps : ∀ y i, ∃ z : Int, b.near m δ x y →
      (-δ≤z ∧ z≤δ) ∧ Close (m i) (b.coord x i-z) (b.coord y i) 0 := by
    intro y i
    by_cases near : b.near m δ x y
    · obtain ⟨k,a,bnd⟩ := near i
      exact ⟨_,fun _ => ⟨⟨a,bnd⟩,k,by omega,by omega⟩⟩
    · exact ⟨0,fun bad => False.elim (near bad)⟩
  have exp : ∀ y, ∃ f : I → Int, ∀ i, b.near m δ x y →
      (-δ≤f i ∧ f i≤δ) ∧ Close (m i) (b.coord x i-f i) (b.coord y i) 0 :=
    fun y => Classical.axiomOfChoice (reps y)
  obtain ⟨g,hit⟩ := Classical.axiomOfChoice exp
  apply (exact_lists (spread δ) l.length).inverse (fun y => l.map (g y))
  · intro y hy
    refine ⟨List.length_map _,?_⟩
    intro z hz
    obtain ⟨i,_,eq⟩ := List.mem_map.mp hz
    exact eq ▸ (hit y i hy).1
  · intro y z hy hz eq
    apply b.inject
    intro i
    have common : g y i=g z i :=
      (List.map_inj_left.mp eq) i (all i)
    have a := (hit y i hy).2
    rw [common] at a
    exact (a.symm.trans (hit z i hz).2).canonical
      (h _ _).1 (h _ _).2 (h _ _).1 (h _ _).2
end Box

end GSH.Mix.External
