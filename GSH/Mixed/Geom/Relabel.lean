module

public import GSH.Mixed.Geom.Projection

@[expose] public section

/-! Changing a payload commutes with the real projection.
In particular the external control may be carried in a second
coordinate, with the base projection independent of it. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.High GSH.Avoider
open scoped Classical
noncomputable section
variable {α M V D D' : Type} {g : RawScale} {R : Raw α g}

namespace Control
variable (K : Control R) (w : Word α) (T : Action α M V) (y : Run α → Prior → D)

theorem relabel_step (f : D → D') (p : Prior) (A : Run α) :
    Tape.mapPayload f (K.step w T y p A) =
      K.step w T (fun B q => f (y B q)) p A := by
  simp only [step,Tape.mapPayload_append,Frame.map_plain,Frame.map_emit]
  rfl

theorem relabel_stream (f : D → D') (p : Prior) (l : List (Run α)) :
    Tape.mapPayload f (K.stream w T y p l) =
      K.stream w T (fun B q => f (y B q)) p l := by
  induction l generalizing p with
  | nil => rfl
  | cons A l ih =>
    rw [stream,Tape.mapPayload_append,relabel_step,ih,stream]

theorem relabel_interval (f : D → D') (p : Prior) (l : List (Run α)) (n : Nat) :
    Tape.mapPayload f (K.interval w T y p l n) =
      K.interval w T (fun B q => f (y B q)) p l n := by
  rw [interval,Tape.mapPayload_append,relabel_stream,Frame.map_plain,interval]

theorem relabel_project (f : D → D') :
    Tape.mapPayload f (K.project w T y) = K.project w T (fun B q => f (y B q)) :=
  K.relabel_interval w T y f _ _ _

theorem paired (z : Run α → Prior → D') :
    Tape.mapPayload Prod.fst (K.project w T (fun A p => (y A p,z A p))) = K.project w T y :=
  K.relabel_project w T _ Prod.fst

theorem assignment_step (p : Prior) (A : Run α) :
    Tape.assignment (K.step w T y p A) =
      if (K.kind (A.count R)).hard then [y A p] else [] := by
  let F := A.frame K w p T (y A p)
  have h₁ : Tape.assignment (Tape.plain (part w p.out (A.input R p)) : Tape α M D g.d) = [] :=
    List.eq_nil_of_length_eq_zero (by simp)
  have h₂ : Tape.assignment F.interior = [] := List.eq_nil_of_length_eq_zero (by simp)
  change Tape.assignment (_ ++ (F.interior ++ [F.closing])) = _
  rw [Tape.assignment_append,h₁,Tape.assignment_append,h₂,List.nil_append,List.nil_append]
  cases h : (K.kind (A.count R)).hard <;>
    simp [F,Tape.assignment,Run.frame,Frame.closing,h]

theorem assignment_stream (p : Prior) (l : List (Run α)) :
    (Tape.assignment (K.stream w T y p l)).length =
      l.countP (fun A => (K.kind (A.count R)).hard) := by
  induction l generalizing p with
  | nil => rfl
  | cons A l ih =>
    rw [stream,Tape.assignment_append,List.length_append,assignment_step,ih,List.countP_cons]
    split <;> simp [Nat.add_comm]

end Control
end
end GSH.Mixed.Geom
