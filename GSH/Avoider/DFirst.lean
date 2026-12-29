module

public import GSH.Avoider.Graph
public import GSH.Avoider.Powers
public import GSH.Avoider.Push
public import GSH.Reduction

@[expose] public section

/-!
Conditional Theorem 6.1 for a finite-state machine. The bound on
period lengths depends on the machine and is chosen before the
exponent. Offers is the remaining finite trial obligation.
-/
set_option autoImplicit false
namespace GSH.Avoider
open scoped Classical
noncomputable section
variable {α Q : Type}

section Extraction
variable [DecidableEq Q] (C : Machine α Q)
  {A : Lang α} {s : Scale} {D : Reader α (Q → Q) (Obs Q)}
  {l : List Q} (nd : l.Nodup) (all : ∀ q, q∈l)
  (inputs : Inputs A (action C l nd all) s D) (her : Hereditary A)
include inputs her

omit her in
theorem difference {w : Word α} (hw : A w) :
    D.value (action C l nd all) s (.inl (basis C.start)) w=
      plus (D.value (action C l nd all) s (.inl zero) w) (basis (C.run w)) := by
  rw [inputs.affine hw (basis C.start),multiplier_basis]
  exact plus_comm _ _

theorem readout :
    both A C.lang=both A (query C (D.system (action C l nd all) s)) := by
  apply GSH.ext
  intro w
  unfold both
  apply and_congr_right
  intro hw
  have diff := difference C nd all inputs hw
  have exactGraph := inputs.graph_value her hw
  constructor
  · intro accepted
    exact ⟨C.run w,accepted,D.value (action C l nd all) s (.inl zero) w,
      (exactGraph _ _).mpr rfl,(exactGraph _ _).mpr diff⟩
  rintro ⟨q,accepts,y,zeroGraph,startGraph⟩
  have fromZero := (exactGraph _ _).mp zeroGraph
  have fromStart := (exactGraph _ _).mp startGraph
  rw [diff,fromZero] at fromStart
  have exactState : C.run w=q := unique_basis fromStart
  change C.accepts (C.run w)
  rwa [exactState]

theorem extract (ha : Listed α) (mild : AtMost 1 A) : AtMost 1 (both A C.lang) := by
  rw [readout C nd all inputs her]
  exact mild.inter (query_height C _ ha ⟨l,all⟩ (D.bounded _ _))
end Extraction

theorem no_alphabet (ha : Listed α) (empty : ¬Nonempty α) (L : Lang α) :
    AtMost 1 L := by
  apply AtMost.up (n:=0) _ (by omega)
  apply bounded_expr ha L 0
  intro w _
  cases w with
  | nil => exact Nat.le_refl _
  | cons a _ => exact False.elim (empty ⟨a⟩)

/-- The power length bound is uniform in m. No decision procedure
for alpha equality or the accepting subset is required. -/
theorem d_first_all (C : Machine α Q) (ha : Listed α) (hq : Listed Q) (offer : Offers) :
    ∃ d : Nat, 0<d ∧ ∀ m, 0<m → ∀ F : Q → Prop,
      AtMost 1 (both (avoid α d m) (fun w => F (C.run w))) := by
  by_cases populated : Nonempty α
  · obtain ⟨l,nd,all⟩ := noRepeats hq
    let T := action C l nd all
    obtain ⟨d,pos,supply⟩ := offer populated ha (hq.arrows hq C.start) (observers_listed hq)
      T (fun _ _ _ => rfl) plus_onto
    refine ⟨d,pos,?_⟩
    intro m mp F
    obtain ⟨s,D,inputs⟩ := supply m mp
    exact extract { C with accepts := F } nd all inputs avoid_hereditary ha ((avoid_height ha).up (by omega))
  exact ⟨1,by omega,fun _ _ _ => no_alphabet ha populated _⟩


theorem d_first (C : Machine α Q) (ha : Listed α) (hq : Listed Q) (offer : Offers) :
    ∃ d : Nat, 0<d ∧ ∀ m, 0<m → AtMost 1 (both (avoid α d m) C.lang) := by
  obtain ⟨d,pos,yes⟩ := d_first_all C ha hq offer
  exact ⟨d,pos,fun m mp => yes m mp C.accepts⟩

/-- The finite-product statement in (6.1). Even the multiplication
laws outside the image of prod are immaterial to this reduction. -/
theorem monoid_first {M : Type} (prod : Word α → M) (mul : M → M → M)
    (append : ∀ u v, prod (u++v)=mul (prod u) (prod v))
    (ha : Listed α) (hm : Listed M) (offer : Offers) :
    ∃ d : Nat, 0<d ∧ ∀ m, 0<m → ∀ F : M → Prop,
      AtMost 1 (both (avoid α d m) (fun w => F (prod w))) := by
  let C : Machine α M := ⟨fun q a => mul q (prod [a]),prod [],fun _ => True⟩
  have fold : ∀ u v, List.foldl C.update (prod u) v=prod (u++v) := by
    intro u v
    induction v generalizing u with
    | nil => simp
    | cons a v ih =>
      rw [List.foldl_cons]
      change List.foldl C.update (mul (prod u) (prod [a])) v=_
      rw [←append,ih,List.append_assoc]
      rfl
  have eq : C.run=prod := funext fun w => fold [] w
  have yes := d_first_all C ha hm offer
  rwa [eq] at yes

end
end GSH.Avoider
