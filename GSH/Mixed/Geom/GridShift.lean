module

public import GSH.Mixed.Geom.Tiles

@[expose] public section

/-! Equivariance of the actual grid, with arbitrary origin and
marker translations. The translation need not be a multiple of S
when the right-boundary origin moves by the same amount. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Mix.Tiles
open scoped Classical
noncomputable section

namespace Translate
variable {P B h W x z l u e : Int} {v w v' w' : Grid}

def By (e : Int) (v w : Grid) : Prop := ∀ x, w (x+e) = (v x).move e

theorem first_eq (P l x e : Int) : first P (l+e) (x+e) = first P l x + e := by
  unfold first
  rw [show x+e-(l+e)=x-l by omega]
  omega

theorem last_eq (h P l e : Int) : last h P (l+e) = last h P l + e := by
  unfold last
  omega

theorem end_eq (P W l u e : Int) : endFill P W (l+e) (u+e) = endFill P W l u + e := by
  unfold endFill
  rw [show u+e-(l+e)=u-l by omega]
  omega

theorem plain_eq (P l e : Int) : By e (plain P l) (plain P (l+e)) := by
  intro x
  simp only [plain,first_eq,Tile.move]

theorem periodic_eq (h P l e : Int) :
    By e (periodic h P l) (periodic h P (l+e)) := by
  intro x
  unfold periodic
  simp only [first_eq,last_eq]
  split
  · rw [ite_eq_left (by omega)]
    exact plain_eq _ _ _ _
  · rw [ite_eq_right (by omega)]
    rfl

theorem join_eq (a : By e v w) (b : By e v' w') (u : Int) :
    By e (GSH.Mix.Tiles.join v v' u) (GSH.Mix.Tiles.join w w' (u+e)) := by
  intro x
  unfold GSH.Mix.Tiles.join
  by_cases t : x<u
  · rw [ite_eq_left (by omega),ite_eq_left t,a x]
  · rw [ite_eq_right (by omega),ite_eq_right t,b x]

theorem filled_eq (P h W l u e : Int) :
    By e (filled P h W l u) (filled P h W (l+e) (u+e)) := by
  unfold filled headGrid
  rw [end_eq]
  exact join_eq (join_eq (periodic_eq _ _ _ _) (periodic_eq _ _ _ _) _) (plain_eq _ _ _) _

theorem reset_eq (a : Program P B) (h : By e v w) (z : Int) :
    By e (a.reset z v) (a.reset (z+e) w) := by
  unfold Program.reset replace
  rw [show z+e-a.lead=z-a.lead+e by omega,show z+e-a.delay=z-a.delay+e by omega,h _]
  exact join_eq (filled_eq _ _ _ _ _ _) h _

theorem run_eq (a : Program P B) (o e : Int) (l : List Int) :
    By e (a.run o l) (a.run (o+e) (l.map (·+e))) := by
  induction l with
  | nil => exact periodic_eq _ _ _ _
  | cons z l ih => exact reset_eq a ih z

theorem later (a : Program P B) (o e x : Int) {l r : List Int}
    (sa : l.Pairwise (· < ·)) (sb : r.Pairwise (· < ·))
    (agree : ∀ z, x+a.delay < z → (z ∈ l ↔ z+e ∈ r)) :
    a.run (o+e) r (x+e) = (a.run o l x).move e := by
  have order : (l.map (·+e)).Pairwise (· < ·) := sa.map _ (by intros; omega)
  have eq : ∀ z : Int, x+e+a.delay < z → (z ∈ r ↔ z ∈ l.map (·+e)) := by
    intro z high
    rw [List.mem_map]
    constructor
    · intro mem
      exact ⟨z-e,(agree _ (by omega)).mpr (by simpa),by omega⟩
    · rintro ⟨y,ym,rfl⟩
      exact (agree y (by omega)).mp ym
  rw [a.right sb,Ordered.filter_eq sb order eq,←a.right order]
  exact run_eq _ _ _ _ _

end Translate
end
end GSH.Mixed.Geom
