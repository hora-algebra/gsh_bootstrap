import Bridge
import GSH.PositiveForm.Occurrences

/-!
# The common dictionary in Mathlib's language semiring

This file is independent of the presentation of generalized expressions.
Its statements use the built-in star, union and product of languages.
The dictionary, the prefix set and the four remaining sets are finsets of words.
-/
set_option autoImplicit false
open scoped Computability
universe u
namespace Dictionary

variable {A : Type u} {B Q : Type}

def words (D : Finset (List A)) : Language A := {w | w ∈ D}

def test (U P E V : Finset (List A)) : Language A :=
  words E + words P * ((words U)∗ * words V)

variable (k : B ≃ A)
open Comparison

private theorem mul_preimage (X Y : Language A) :
    pull k (X * Y) = GSH.join (pull k X) (pull k Y) := by
  apply GSH.ext
  intro w
  change w.map k ∈ X * Y ↔ _
  rw [Language.mem_mul]
  constructor
  · rintro ⟨x, hx, y, hy, eq⟩
    obtain ⟨v,rfl⟩ := k.surjective.list_map x
    obtain ⟨t,rfl⟩ := k.surjective.list_map y
    exact ⟨v,t,hx,hy,k.injective.list_map ((List.map_append ..).trans eq).symm⟩
  · rintro ⟨v,t,hv,ht,rfl⟩
    exact ⟨v.map k,hv,t.map k,ht,(List.map_append ..).symm⟩

noncomputable def image (l : List (List B)) : Finset (List A) := by
  classical
  exact (l.map (List.map k)).toFinset

private theorem image_preimage (l : List (List B)) :
    pull k (words (image k l)) = fun w => w ∈ l := by
  classical
  apply GSH.ext
  intro w
  change w.map k ∈ (l.map (List.map k)).toFinset ↔ w ∈ l
  rw [List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨v,hv,eq⟩
    exact (k.injective.list_map eq : v=w) ▸ hv
  · exact fun h => ⟨w,h,rfl⟩

private theorem image_onto (D : Finset (List A)) :
    ∃ l : List (List B), image k l = D := by
  classical
  obtain ⟨l,e⟩ := k.surjective.list_map.list_map D.toList
  refine ⟨l,?_⟩
  unfold image
  rw [e]
  exact Finset.ext fun _ => List.mem_toFinset.trans Finset.mem_toList

private theorem test_preimage (U P E V : List (List B)) :
    pull k (test (image k U) (image k P) (image k E) (image k V)) =
      GSH.PositiveForm.side U ⟨E,P,V⟩ := by
  change GSH.either (pull k (words (image k E)))
    (pull k (words (image k P) * ((words (image k U))∗ * words (image k V)))) = _
  rw [mul_preimage,mul_preimage,pull_star]
  simp only [image_preimage]
  rfl

/-- For a fixed DFA, both the dictionary and the initial set can be chosen
independently of the subset of accepting states. The union of the two tests
is the whole free monoid. The intersection is the selected language. -/
theorem simultaneous [Finite A] [Fintype Q] (M : DFA A Q) :
    ∃ U P : Finset (List A), ∀ F : Set Q, ∃ E V : Bool → Finset (List A),
      let X := test U P (E false) (V false)
      let Y := test U P (E true) (V true)
      X ⊔ Y = ⊤ ∧ X ⊓ Y = ({w | M.eval w ∈ F} : Language A) := by
  classical
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin A
  let k := e.symm
  obtain ⟨U,P,obs⟩ := GSH.PositiveForm.cover (listed (Fin n)) (listed Q) (machine k M)
  refine ⟨image k U,image k P,fun F => ?_⟩
  obtain ⟨E,V,h⟩ := obs (fun q => decide (q ∈ F))
  refine ⟨fun b => image k (E b),fun b => image k (V b),?_⟩
  let Z (b : Bool) := test (image k U) (image k P) (image k (E b)) (image k (V b))
  have hz (b : Bool) (w : List (Fin n)) :
      w.map k ∈ Z b ↔ GSH.PositiveForm.side U ⟨E b,P,V b⟩ w :=
    Iff.of_eq (congrFun (test_preimage k U P (E b) (V b)) w)
  constructor
  · apply Language.ext
    intro w
    obtain ⟨v,rfl⟩ := k.surjective.list_map w
    change (v.map k ∈ Z false ∨ v.map k ∈ Z true) ↔ True
    rw [hz,hz]
    exact iff_true_intro (h v).1
  · apply Language.ext
    intro w
    obtain ⟨v,rfl⟩ := k.surjective.list_map w
    change (v.map k ∈ Z false ∧ v.map k ∈ Z true) ↔
      (v.map k).foldl M.step M.start ∈ F
    rw [hz,hz,List.foldl_map]
    exact (h v).2.symm.trans decide_eq_true_iff

/-- The statement of Theorem 1.2 over the original alphabet, in Mathlib notation. -/
theorem normal_form [Finite A] (L : Language A) :
    L.IsRegular ↔ ∃ (U P : Finset (List A)) (E V : Bool → Finset (List A)),
      let X := test U P (E false) (V false)
      let Y := test U P (E true) (V true)
      X ⊔ Y = ⊤ ∧ X ⊓ Y = L := by
  constructor
  · rintro ⟨Q,hQ,M,rfl⟩
    obtain ⟨U,P,h⟩ := simultaneous M
    exact ⟨U,P,h M.accept⟩
  · rintro ⟨U,P,E,V,_,h⟩
    obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin A
    let k := e.symm
    obtain ⟨u,rfl⟩ := image_onto k U
    obtain ⟨p,rfl⟩ := image_onto k P
    obtain ⟨a,ha⟩ := image_onto k (E false)
    obtain ⟨b,hb⟩ := image_onto k (E true)
    obtain ⟨s,hs⟩ := image_onto k (V false)
    obtain ⟨t,ht⟩ := image_onto k (V true)
    change test _ _ (E false) (V false) ⊓ test _ _ (E true) (V true) = L at h
    rw [←ha,←hb,←hs,←ht] at h
    rw [regular_iff k, GSH.regular_iff_intersection (listed (Fin n)),←h]
    refine ⟨u,p,(fun z => if z then b else a),(fun z => if z then t else s),fun w => ?_⟩
    exact and_congr (Iff.of_eq (congrFun (test_preimage k u p a s) w))
      (Iff.of_eq (congrFun (test_preimage k u p b t) w))

end Dictionary

#print axioms Dictionary.simultaneous
#print axioms Dictionary.normal_form
