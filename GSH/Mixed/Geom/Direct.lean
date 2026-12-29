module

public import GSH.Mixed.Geom.Crossing

@[expose] public section

/-!
Two protected literal strips meeting at a raw seam with no pads.
No prior choice of support at the seam is needed.
-/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

variable {a b n d m n₂ d₂ m₂ : Nat} {l r : List (Run α)}
  {y : Run α → Prior → D}

theorem Control.Valid.cut_before (valid : K.Valid w p l) (start : p.out≤n) :
    ∃ u v, l=u++v ∧ (K.next w p u).out≤n ∧ ∀ F∈v, n<F.stop R := by
  induction l generalizing p with
  | nil => exact ⟨[],[],rfl,start,by simp⟩
  | cons F l ih =>
    by_cases reach : F.output K w p≤n
    · obtain ⟨u,v,rfl,hi,after⟩ := ih valid.rest reach
      exact ⟨F::u,v,rfl,hi,after⟩
    refine ⟨[],F::l,rfl,start,?_⟩
    intro X mem
    rcases List.mem_cons.mp mem with rfl|mem
    · have := valid.ready.early
      omega
    · obtain ⟨u,v,rfl⟩ := List.append_of_mem mem
      have next : F.output K w p≤X.input R (K.next w (F.after K w p) u) :=
        Nat.le_trans valid.rest.split.1.increasing valid.rest.split.2.ready.early.1
      have := valid.rest.split.2.ready.early
      omega

theorem direct_count (inc : Incoming K w a) (out : Outgoing K w a)
    (left : Bare R w d a m) (short : m≤g.period)
    (bounded : d+g.d+m*g.d≤n)
    (right : Bare R w a d₂ m₂) (short₂ : m₂≤g.period)
    (bounded₂ : n₂+g.d+m₂*g.d≤d₂)
    (yes : F.Yes R w (2*K.pre)) (enter : F.start R<n₂) (meet : n<F.stop R) :
    F.count R<g.period := by
  have := K.wide
  have := g.positive
  by_cases old : F.stop R<a
  · exact Nat.lt_of_lt_of_le (left.ends yes (by omega) (by omega) (by omega)) short
  by_cases late : a<F.start R
  · exact Nat.lt_of_lt_of_le (right.starts yes (by omega) (by omega) (by omega)) short₂
  exact across inc out yes (by omega) (by omega)

theorem direct_spelling (inc : Incoming K w a) (out : Outgoing K w a)
    (left : Bare R w d a m) (short : m≤g.period)
    (bounded : d+g.d+m*g.d≤n) (inward : n≤a)
    (right : Bare R w a d₂ m₂) (short₂ : m₂≤g.period)
    (bounded₂ : n₂+g.d+m₂*g.d≤d₂) (inward₂ : a≤n₂)
    (live : n₂≤w.length) (T : Action α M V) (y : Run α → Prior → D) :
    ∃ l r u v, Join K w l [] r a a ∧
      Tape.letters (K.project w T y)=u++part w n a++part w a n₂++v ∧
      Join.contact K w l a=u.length+((a-n:Nat):Int) := by
  have ok := K.run_valid w
  obtain ⟨l,r,pos,early,late⟩ := ok.cut_before (show Prior.first.out≤n from Nat.zero_le _)
  rw [pos] at ok
  have safe : Unchanged R r n₂ := by
    intro F mem first
    have yes := (K.mem_runs w).mp (show F ∈ _ by rw [pos];exact List.mem_append_right _ mem)
    exact direct_count inc out left short bounded right short₂ bounded₂
      yes first (late _ mem)
  obtain ⟨v,eq⟩ := safe.letters ok.split.2 live T y (by omega)
  let u := Tape.letters (K.interval w T y .first l n)
  refine ⟨l,r,u,v,Join.direct pos a,?_,?_⟩
  · unfold u
    rw [Control.project,pos,Control.interval_append,Tape.letters_append,eq,
      ←part_append w early (show n≤n₂ by omega),←part_append w inward inward₂,
      Control.interval,Tape.letters_append,Tape.letters_plain]
    simp only [List.append_assoc]
  · have size := ok.split.1.interval_length T y early (show n≤w.length by omega)
    simp only [show Prior.first.out=0 from rfl,Nat.zero_add] at size
    unfold Join.contact u
    omega

end
end GSH.Mixed.Geom
