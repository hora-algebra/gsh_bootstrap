module

public import GSH.Mixed.Geom.Projection

@[expose] public section

/-! Exact retained positions and displacements by deleted turns. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.High GSH.Avoider
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {g : RawScale} {R : Raw α g}

namespace Control
variable (K : Control R) (w : Word α) (T : Action α M V) (y : Run α → Prior → D)

def loss : Prior → List (Run α) → Nat
  | _, [] => 0
  | p, A::l => (A.plan K w p).del K * A.q + loss (A.after K w p) l

theorem loss_append (p : Prior) (l r : List (Run α)) :
    K.loss w p (l++r) = K.loss w p l + K.loss w (K.next w p l) r := by
  induction l generalizing p with
  | nil => simp [loss,next]
  | cons A l ih => simp only [List.cons_append,loss,next,ih,Nat.add_assoc]

theorem loss_period (p : Prior) (l : List (Run α)) : g.period ∣ K.loss w p l := by
  induction l generalizing p with
  | nil => exact Nat.dvd_zero _
  | cons A l ih =>
    exact Nat.dvd_add (Nat.dvd_mul_right_of_dvd ((A.plan K w p).del_divides K) A.q) (ih _)

variable {K w} {p : Prior} {l r : List (Run α)} {A : Run α} {n : Nat}

theorem step_letters (a : A.Ready K w p) :
    Tape.letters (K.step w T y p A) =
      part w p.out (A.input R p) ++ part w (A.eraseEnd K w p) (A.output K w p) := by
  rw [step,Tape.letters_append,Tape.letters_plain,Frame.letters_emit,a.retained_part (T:=T)
    (y:=y A p)]

theorem step_length (a : A.Ready K w p) :
    p.out + (Tape.letters (K.step w T y p A)).length + (A.plan K w p).del K*A.q =
      A.output K w p := by
  have := a.early
  have := a.within
  have := a.erase_length
  rw [step_letters T y a,List.length_append,part_length w (by omega),part_length w a.within]
  omega

namespace Valid

theorem stream_length (h : K.Valid w p l) :
    p.out + (Tape.letters (K.stream w T y p l)).length + K.loss w p l =
      (K.next w p l).out := by
  induction h with
  | nil => simp [next,loss,stream,Tape.letters]
  | @cons p A l a b ih =>
    have := step_length T y a
    rw [stream,Tape.letters_append,List.length_append,loss,next]
    change A.output K w p + _ + _ = _ at ih
    omega

theorem interval_length (h : K.Valid w p l) (left : (K.next w p l).out ≤ n)
    (right : n ≤ w.length) :
    p.out + (Tape.letters (K.interval w T y p l n)).length + K.loss w p l = n := by
  rw [interval,Tape.letters_append,List.length_append,Tape.letters_plain,part_length w right]
  have := h.stream_length T y
  omega

end Valid

theorem project_length (K : Control R) (w : Word α) :
    (Tape.letters (K.project w T y)).length + K.loss w .first (K.runs w) = w.length := by
  have h := K.run_valid w
  have z := h.interval_length T y (h.within (Nat.zero_le _)) (Nat.le_refl _)
  simpa only [project,Prior.first,Nat.zero_add] using z

end Control
end
end GSH.Mixed.Geom
