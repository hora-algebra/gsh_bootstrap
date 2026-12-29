module

public import GSH.Mixed.Geom.Smooth
public import GSH.Incidence.Literal

@[expose] public section

/-! Traces measured at letter cuts. Administrative symbols
without presence do not influence products, regardless of
the placement of the last unresolved input or passive output. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom.Tape
open GSH.Avoider GSH.High
open scoped Classical
noncomputable section

variable {α M V D : Type} {L d : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {t u v w : Tape α M D g.d}
  {x b c z i j h : Nat} {a : α}


variable {l r v₀ u₀ : Tape α M D d} {σ : Symbol α M D d}

theorem between_cons_beg (jp : 0<j) :
    between (σ::u₀) 0 j=σ::between u₀ 0 (j-headAt [σ]) := by
  rw [between,between,index_zero,index_zero,index_cons jp,List.take_succ_cons,
    List.drop_zero,List.drop_zero]

theorem between_cons_next (ip : 0<i) (jp : 0<j) :
    between (σ::u₀) i j=between u₀ (i-headAt [σ]) (j-headAt [σ]) := by
  rw [between,between,index_cons ip,index_cons jp,List.take_succ_cons,List.drop_succ_cons]

theorem prod_between_clear (laws : Laws T) (lo : i≤j)
    (pure : ∀ k, k<j → ¬Touches u₀ k) :
    prod T (between u₀ i j)=T.prod (letters (between u₀ i j)) := by
  induction u₀ generalizing i j with
  | nil =>
    change T.unit=T.prod []
    exact T.nil.symm
  | cons σ u ih =>
    by_cases jp : j=0
    · rw [show i=j by omega,between_equal]
      exact T.nil.symm
    have right : 0<j := by omega
    have pure' : ∀ k, k<j-headAt [σ] → ¬Touches u k := by
      intro k hi present
      exact pure _ (by omega) (present.right [σ])
    by_cases pos : i=0
    · rw [pos,between_cons_beg right,prod,ih (Nat.zero_le _) pure']
      cases σ with
      | stamp m => exact (pure 0 right (Or.inl rfl)).elim
      | letter c => exact (T.append [c] _).symm
      | _ => exact laws.left _
    rw [between_cons_next (by omega) right]
    exact ih (by omega) pure'

theorem between_reaches (first : i≤headAt l) (last : headAt l<j) :
    between (l++v₀) i j =
      l.drop (index l i)++between v₀ 0 (j-headAt l) := by
  rw [between,between,index_zero,List.drop_zero,index_first first,index_later last,List.take_append,
    List.take_of_length_le (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
    List.drop_append_of_le_length (index_le ..)]

theorem between_near (first : headAt l<i) (last : headAt l<j) :
    between (l++v₀) i j =
      between v₀ (i-headAt l) (j-headAt l) := by
  rw [between,between,index_later first,index_later last,List.take_append,
    List.take_of_length_le (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
    ←List.drop_drop,List.drop_left]
  
end
end GSH.Mixed.Geom.Tape
