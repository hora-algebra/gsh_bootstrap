module

public import GSH.Boundary.Reduce
public import GSH.Mixed.Geom.BalancePivot
public import GSH.Mixed.Geom.WestBuild

@[expose] public section

/-! On two possible right continuations, a support crossing
the same shifted left edge has the same starting phase and the
same complete predecessor list. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

open Tape
variable {l m r : List (Run α)} {y : Run α → Prior → D}
  {U Z : Panel K w T t} {a b c n n₂ : Nat}
  {B Q X : Group α} {q : List (Group α)}

variable {G H : Run α} {d k : Nat} {w' w'' : Word α} {y' : Run α → Prior → D}
variable {P : Pins K} {e : Nat} {l' r' : List (Run α)}

variable {p' : Prior} {F' G' : Run α} {t' : Tape α M D g.d}
  {A' : Timeline T R s C L D} {U' : Panel K w' T t'} {z' : Nat}


variable {y'' : Run α → Prior → D}

theorem WestData.pair (one : WestData K w a y y') (two : WestData K w a y y'')
    (first : Fragment R w w' 0 a) (second : Fragment R w w'' 0 a) :
    Fragment R w' w'' 0 a ∧ WestData K w' a y' y'' := by
  refine ⟨first.symm.then_same second,?_⟩
  intro F old p ready
  have west : F.Ready K w p := ⟨first.symm.yes ready.run (Or.inl rfl) old,ready.starts⟩
  exact (one F old p west).symm.trans (two F old p west)

namespace Shifted

theorem head_common (one : Shifted P w a F) (two : Shifted P w' a G)
    (frag : Fragment R w w' 0 a) :
    F.lo=G.lo ∧ F.q=G.q ∧ F.f=G.f := by
  have := one.support.offset
  have := two.support.offset
  have := one.past
  have := two.past
  have := one.live
  have := two.live
  obtain ⟨J,lo,q,f,e,ok⟩ :=
    frag.forward one.support (Or.inl rfl) (by omega)
  have now : J.Yes R w' 0 := ⟨ok,Nat.zero_le _⟩
  have eq := now.unique two.support (by omega)
  subst J
  exact ⟨lo.symm,q.symm,f.symm⟩

theorem head_start (one : Shifted P w a F) (two : Shifted P w' a G)
    (frag : Fragment R w w' 0 a) : F.start R=G.start R := by
  obtain ⟨lo,q,f⟩ := one.head_common two frag
  rw [Run.start,Run.start,lo,q,f]

theorem list_eq (one : Shifted P w a U.run) (whereAt : U.At y l r) :
    l=K.closedRuns w a := by
  obtain ⟨m,eq,after⟩ := Control.prior_closed whereAt.split one.live
  cases m with
  | nil => exact eq.trans (List.append_nil _)
  | cons F m =>
    have late := after F List.mem_cons_self
    have mem : F∈l := eq ▸ List.mem_append_right _ List.mem_cons_self
    have ord := K.runs_sorted w
    rw [whereAt.split] at ord
    have old := (List.pairwise_append.mp ord).2.2 _ mem _ List.mem_cons_self
    have yes := (K.mem_runs w).mp (show F∈K.runs w by
      rw [whereAt.split];exact List.mem_append_left _ mem)
    have := K.wide
    have := one.support.offset
    have := one.past
    have := yes.ordered one.support (by omega) old
    omega

end Shifted

end
end GSH.Mixed.Geom
