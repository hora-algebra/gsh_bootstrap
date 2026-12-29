module

public import GSH.Beacon.Witness

@[expose] public section

/-!
Extract the three oriented families of §20.6 from actual
weak partner sets. Signs agree across visits because tests
refer to the same raw item in the catalog.
-/
set_option autoImplicit false
namespace GSH.Beacon
open Mix Mix.Residues Mix.Addresses Mix.Carry
open scoped Classical
noncomputable section
open Mixed.PacketSpec
variable {A : Type} {p : Param}
open Opportunity Recall Counter
variable {I : Type} {U : Line} {δ g k n h b q : Nat} {T : Tables p} {C : Catalog p}
  {P : Path U}

theorem close_pair (metric : U.Measured δ g) (live : b+n≤P.last+1)
    (short : n≤width k) {i j : Nat} (l : b≤i) (r : i<b+n) (m : b≤j) (u : j<b+n) :
    distance (P.cost δ i) (P.cost δ j) (100*width k*δ) := by
  suffices a : ∀ i j, b≤i → i<b+n → b≤j → j<b+n →
      P.cost δ i≤P.cost δ j+100*width k*δ from ⟨a i j l r m u,a j i m u l r⟩
  intro x y hx hr hy hs
  by_cases e : x≤y
  · have := P.monotone δ e (by omega);omega
  · have v := P.cost_upper metric (i:=y) (j:=x) (by omega) (by omega)
    have t := Nat.mul_le_mul_right δ (show x-y≤width k by omega)
    rw [Nat.mul_assoc]
    omega

namespace Catalog
variable (C : Catalog p) (T : Tables p) (P : Path U) (δ k : Nat)
def lost (t : Nat) := C.loss T δ k (P.cost δ t)

structure Marking where
  item : Nat → Nat
  skip : Nat → Nat → Option Nat
  real : ∀ i, C.lost T P δ k i → C.actual (item i)
  near : ∀ i, C.lost T P δ k i → distance (P.cost δ i) (C.place (item i)) (radius k*δ)
  known : ∀ i, C.lost T P δ k i → ∀ j, C.other δ k (P.cost δ i) (item i) j →
    (¬∃ x, x<20 ∧ skip i x=some j) →
     (item i<j → T.tests (C.goal (item i)) (C.goal j).ahead) ∧
     (j<item i → T.past (C.goal (item i)) (C.goal j).back)

theorem marking : Nonempty (C.Marking T P δ k) := by
  let w := fun i => C.skipped T (δ:=δ) (k:=k) (t:=P.cost δ i)
  let x := fun i => if h : C.lost T P δ k i then (w i h).choose else 0
  let y := fun i => if h : C.lost T P δ k i then (w i h).choose_spec.choose else fun _ => none
  refine ⟨x,y,?_,?_,?_⟩
  · intro i h
    simp only [x,dite_eq_left h]
    exact (w i h).choose_spec.choose_spec.1
  · intro i h
    simp only [x,dite_eq_left h]
    exact (w i h).choose_spec.choose_spec.2.1
  · intro i h
    simp only [x,y,dite_eq_left h]
    exact (w i h).choose_spec.choose_spec.2.2

variable {C T P δ k}

namespace Marking
variable (M : C.Marking T P δ k)

def data (o : Fin 3) : Evidence where
  active i := C.lost T P δ k i ∧ (C.goal (M.item i)).sign=o
  item := M.item
  skip := M.skip
  sign a b := T.tests (C.goal a) (C.goal b).ahead

theorem placed (metric : U.Measured δ g) (live : b+n≤P.last+1)
    (short : n≤width k) (o : Fin 3) :
    Located P δ k b n (M.data o) := by
  have inc : ∀ i j, b≤i → i<b+n → b≤j → j<b+n →
      (M.data o).active i → (M.data o).active j →
      C.other δ k (P.cost δ i) (M.item i) (M.item j) := by
    intro i j l r u v x y
    have e := (close_pair metric live short l r u v).add (M.near j y.1)
    rw [←Nat.add_mul] at e
    exact ⟨M.real _ y.1,e,x.2.trans y.2.symm⟩
  refine ⟨⟨?_,?_⟩,C.place,fun i _ _ x => M.near i x.1⟩
  · intro i j l r u v x y lt haveIt
    exact (M.known i x.1 _ (inc i j l r u v x y) haveIt).1 lt
  · intro i j l r u v x y lt haveIt
    have past := (M.known j y.1 _ (inc j i u v l r y x) haveIt).2 lt
    exact fun a => T.opposition (x.2.trans y.2.symm) a past

end Marking

theorem segment (metric : U.Measured δ g) (live : b+n≤P.last+1)
    (short : n≤width k) :
    Local P δ k b n (C.lost T P δ k) := by
  obtain ⟨M⟩ := C.marking T P δ k
  refine ⟨_,_,_,M.placed metric live short 0,M.placed metric live short 1,
    M.placed metric live short 2,?_⟩
  intro i _ _ x
  simp only [Marking.data,x,true_and]
  omega

end Catalog

end
end GSH.Beacon
