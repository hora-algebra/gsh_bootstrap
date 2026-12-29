module

public import GSH.Mixed.Geom.Protected

@[expose] public section

/-!
The dual raw suffix assertion, allowing arbitrary earlier
shortenings. The representative may move an erasure across a
prefix, but no stamp is moved by this theorem. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

variable {a b n d m : Nat} {B : Group α} {q : List (Group α)}
  {l r : List (Run α)} {y : Run α → Prior → D}

def SameEnd (R : Raw α g) (l : List (Run α)) (n : Nat) : Prop :=
  ∀ F∈l, n<F.stop R → F.count R<g.period

theorem SameEnd.letters (safe : SameEnd R l n) (valid : K.Valid w p l)
    (left : p.out≤n) (early : n≤a) (after : (K.next w p l).out≤a)
    (T : Action α M V) (y : Run α → Prior → D) :
    ∃ u, Tape.letters (K.interval w T y p l a)=u++part w n a := by
  induction l generalizing p n with
  | nil =>
    exact ⟨part w p.out n,by
      rw [Control.interval,Control.stream,List.nil_append,Tape.letters_plain,Control.next,
        part_append w left early]⟩
  | cons F l ih =>
    rw [Control.interval_cons,Tape.letters_append]
    by_cases earlier : F.output K w p≤n
    · obtain ⟨u,e⟩ := ih (fun _ h => safe _ (List.mem_cons_of_mem _ h)) valid.rest
        earlier early after
      rw [e,←List.append_assoc]
      exact ⟨_,rfl⟩
    have past : F.output K w p≤a := Nat.le_trans valid.rest.increasing after
    have clear : (F.plan K w p).del K=0 :=
      Plan.del_lt (safe _ (by simp) (Nat.lt_of_lt_of_le (by omega) valid.ready.early.2.2.2))
    have later : Unchanged R l a := by
      intro X mem _
      have incoming : F.output K w p ≤ X.stop R := by
        obtain ⟨u,v,e⟩ := List.append_of_mem mem
        have h := valid.rest
        rw [e] at h
        exact Nat.le_trans h.split.1.increasing (Nat.le_trans h.split.2.ready.early.1
          (Nat.le_trans h.split.2.ready.early.2.1
            (Nat.le_trans h.split.2.ready.early.2.2.1 h.split.2.ready.early.2.2.2)))
      exact safe X (List.mem_cons_of_mem _ mem) (by omega)
    have entire : Tape.letters (K.interval w T y (F.after K w p) l a) =
        part w (F.output K w p) a := by
      apply full later valid.rest after
    rw [entire,Control.step_letters T y valid.ready,valid.ready.same_edge clear]
    have := valid.ready.early
    rw [part_append w (by omega) (by omega),part_append w (by omega) past]
    exact ⟨_,(part_append w left early).symm⟩
where
  full {l : List (Run α)} {p : Prior}
      (short : Unchanged R l a) (good : K.Valid w p l)
      (later : (K.next w p l).out≤a) :
      Tape.letters (K.interval w T y p l a)=part w p.out a := by
    induction l generalizing p with
    | nil => exact Tape.letters_plain _
    | cons X l ih =>
      have := good.ready.early
      have pos : X.output K w p ≤ a := Nat.le_trans good.rest.increasing later
      have clear : (X.plan K w p).del K=0 := by
        have := good.ready.port_trims
        have := good.ready.run.span
        have := K.wide
        have := g.positive
        exact Plan.del_lt (short _ (by simp) (by omega))
      rw [Control.interval_cons,Tape.letters_append,Control.step_letters T y good.ready,
        good.ready.same_edge clear,ih (fun _ mem => short _ (List.mem_cons_of_mem _ mem))
          good.rest later]
      change _ ++ part w (X.output K w p) a = _
      rw [part_append w (by omega) (by omega),part_append w (by omega) pos]

end
end GSH.Mixed.Geom
