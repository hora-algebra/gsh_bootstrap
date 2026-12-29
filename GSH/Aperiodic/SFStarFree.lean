module

public import GSH.Aperiodic.SFLocal
public import GSH.Aperiodic.Necessity
public import GSH.Reduction

@[expose] public section

/-!
The syntactic monoid of a regular language is finite because equality
of state transformations implies equality in every two-sided context.
A uniform stabilization exponent for all contexts is also an exponent
for its syntactic monoid, so the local-divisor theorem applies.
-/

set_option autoImplicit false
namespace GSH

namespace SF

variable {A : Type} (L : Lang A)

def context : Setoid (Word A) where
  r u v := ∀ x z, L (x ++ u ++ z) ↔ L (x ++ v ++ z)
  iseqv := {
    refl := fun _ _ _ => Iff.rfl
    symm := fun h x z => (h x z).symm
    trans := fun p q x z => (p x z).trans (q x z) }

abbrev Syntactic := Quotient (context L)

def point (u : Word A) : Syntactic L := Quotient.mk (context L) u

theorem syntacticPairProductRespects {u v w t : Word A}
    (h : (context L).r u w) (k : (context L).r v t) :
    point L (u ++ v) = point L (w ++ t) := by
  apply Quotient.sound
  intro x z
  have a := h x (v ++ z)
  have b := k (x ++ w) z
  simp only [List.append_assoc] at a b ⊢
  exact a.trans b

def product : Syntactic L → Syntactic L → Syntactic L :=
  Quotient.lift₂ (fun u v => point L (u ++ v)) (fun _ _ _ _ => syntacticPairProductRespects L)

def syntacticMonoid : Monoid (Syntactic L) where
  one := point L []
  mul := product L
  left := fun u => Quotient.inductionOn u (fun _ => rfl)
  right := fun u => Quotient.inductionOn u (fun w =>
    congrArg (point L) (List.append_nil w))
  assoc := fun u v w => Quotient.inductionOn₃ u v w (fun x y z =>
    congrArg (point L) (List.append_assoc x y z))

def syntacticMap : (syntacticMonoid L).Hom A where
  read := point L
  nil := rfl
  append := fun _ _ => rfl

def accepts : Syntactic L → Prop :=
  Quotient.lift L (by
    intro u v h
    apply propext
    simpa using h [] [])

theorem power (y : Word A) (n : Nat) :
    (syntacticMonoid L).pow (point L y) n = point L (Aperiodic.copies n y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Monoid.pow, ih, Aperiodic.copies_succ]
    rfl

theorem stable (h : Aperiodic L) : (syntacticMonoid L).Stable := by
  obtain ⟨n, step⟩ := h
  intro m
  refine Quotient.inductionOn m (fun y => ⟨n, ?_⟩)
  change (syntacticMonoid L).pow (point L y) n = (syntacticMonoid L).pow (point L y) (n+1)
  rw [power, power]
  exact Quotient.sound (fun x z => step x y z)

variable {Q : Type} (C : Machine A Q)

def effect (u : Word A) : Q → Q := fun q => u.foldl C.update q

theorem same_point {u v : Word A} (h : effect C u = effect C v) :
    point C.lang u = point C.lang v := by
  apply Quotient.sound
  intro x z
  have e := congrFun h (x.foldl C.update C.start)
  simp only [effect] at e
  simp only [Machine.lang, Machine.run, List.foldl_append, e]

theorem finite (h : Regular L) : Listed (Syntactic L) := by
  classical
  obtain ⟨Q, C, hq, rfl⟩ := h
  obtain ⟨fs, all⟩ := hq.arrows hq C.start
  let repr (f : Q → Q) :=
    if yes : ∃ w, effect C w = f then yes.choose else ([] : Word A)
  have representative (u : Word A) : effect C (repr (effect C u)) = effect C u := by
    have yes : ∃ w, effect C w = effect C u := ⟨u, rfl⟩
    dsimp only [repr]
    rw [dite_eq_left yes]
    exact yes.choose_spec
  refine ⟨fs.map (fun f => point C.lang (repr f)), ?_⟩
  intro m
  refine Quotient.inductionOn m (fun u => ?_)
  exact List.mem_map.mpr ⟨effect C u, all _, same_point C (representative u)⟩

end SF

/-- Schützenberger's converse for regular languages over a finite alphabet. -/
theorem aperiodic_starFree {A : Type} {L : Lang A} (ha : Listed A)
    (h : Regular L) (a : Aperiodic L) : AtMost 0 L :=
  (SF.syntacticMap L).starFree ha (SF.finite L h) (SF.stable L a) (SF.accepts L)

/-- Equivalence between generalized height zero and two-sided stabilization. -/
theorem starFree_iff_aperiodic {A : Type} {L : Lang A} (ha : Listed A)
    (h : Regular L) : AtMost 0 L ↔ Aperiodic L :=
  ⟨starFree_aperiodic, aperiodic_starFree ha h⟩

end GSH
