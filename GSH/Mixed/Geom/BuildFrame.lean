module

public import GSH.Mixed.Geom.Spelling

@[expose] public section

/-! Actual emitted frame, with trims in letters. Clamping
totalizes the definition away from verified raw supports. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.High GSH.Mix.Period GSH.Avoider
open scoped Classical
noncomputable section

variable {α M V D : Type} {g : RawScale} {R : Raw α g}

def clamp (m n : Nat) : Fin (m+1) := ⟨min n m,by omega⟩

theorem clamp_ok {m n : Nat} (h : n ≤ m) : (clamp m n).val=n := Nat.min_eq_left h

namespace Frame

def value (T : Action α M V) : Option M → M
  | none => T.unit
  | some m => m

theorem place_prod {T : Action α M V} (laws : Laws T) (m : Option M) (D : Type) (d : Nat) :
    Tape.prod T (place m : Tape α M D d) = value T m := by
  cases m with
  | none => rfl
  | some m => exact Tape.prod_single laws _

theorem before_prod {T : Action α M V} (laws : Laws T) {d : Nat} (f : Frame α M D d) :
    Tape.prod T f.before = value T f.initial := by
  unfold before
  split <;> simp only [Tape.prod_append laws,place_prod laws,
    opening,Symbol.value,Tape.prod,laws.left]

theorem emit_prod {T : Action α M V} (laws : Laws T) {d : Nat} (f : Frame α M D d) :
    Tape.prod T f.emit = T.mul (T.mul (value T f.initial) (T.prod f.writing)) (value T f.terminal) := by
  simp only [emit,interior,Tape.prod_append laws,Tape.prod_single laws,
    closing,Symbol.value,laws.right,Tape.prod_plain,place_prod laws,before_prod laws]

end Frame

namespace Run
variable (A : Run α) (K : Control R) (w : Word α) (p : Prior) (T : Action α M V)

def deleted := power (A.template R) ((A.plan K w p).del K)

def initial : Option M :=
  if (A.plan K w p).stamp K ∧ A.q ≤ K.Q₀ then some (T.prod (A.deleted K w p)) else none

def terminal : Option M :=
  if (A.plan K w p).stamp K ∧ K.Q₀ < A.q then some (T.prod (A.deleted K w p)) else none

def frame (y : D) : Frame α M D g.d where
  q := clamp g.d A.q
  phase := A.phase R
  startTrim := clamp (3*g.d) (A.entry R p*A.q)
  endTrim := clamp (3*g.d) ((A.count R - (A.plan K w p).v K)*A.q)
  initial := A.initial K w p T
  extra := (A.plan K w p).extra K
  copies := (A.plan K w p).copies K
  terminal := A.terminal K w p T
  kind := K.kind (A.count R)
  payload := y

variable {A K w p T} {y : D}
namespace Ready

theorem frame_q (a : A.Ready K w p) : (A.frame K w p T y).q.val = A.q :=
  clamp_ok a.run.small

theorem frame_trims (a : A.Ready K w p) :
    (A.frame K w p T y).startTrim.val = A.entry R p*A.q ∧
    (A.frame K w p T y).endTrim.val = (A.count R-(A.plan K w p).v K)*A.q :=
  ⟨clamp_ok a.good.input,clamp_ok a.good.v_trim⟩

theorem admissible (a : A.Ready K w p) :
    (A.frame K w p T y).Admissible (80*g.base) := by
  constructor
  · rw [a.frame_q]; exact a.run.positive
  · rw [a.frame_q]; exact a.run.phase
  · rw [a.frame_q,(a.frame_trims).1]; exact Nat.dvd_mul_left _ _
  · rw [a.frame_q,(a.frame_trims).2]; exact Nat.dvd_mul_left _ _
  · change A.initial K w p T = none ∨ A.terminal K w p T = none
    unfold initial terminal
    split
    next h => exact Or.inr (ite_eq_right (fun z => Nat.not_lt.mpr h.2 z.2))
    next _ => exact Or.inl rfl
  · intro active
    obtain ⟨large,no,extra⟩ := a.good.retained active
    rw [a.frame_q]
    exact ⟨Nat.le_trans large (Nat.le_mul_of_pos_right _ a.run.positive),
      by simp [frame,initial,no],extra,by simp [frame,terminal,no]⟩

theorem block (a : A.Ready K w p) : (A.frame K w p T y).block = A.template R := by
  rw [Frame.block,a.frame_q]
  exact a.run.block

theorem writing (a : A.Ready K w p) :
    (A.frame K w p T y).writing = power (A.template R) ((A.plan K w p).copies K) := by
  rw [Frame.writing,a.block]
  rfl

theorem retained_part (a : A.Ready K w p) :
    part w (A.eraseEnd K w p) (A.output K w p) = (A.frame K w p T y).writing := by
  have := g.positive
  have := K.wide
  have fit := a.good.v_bounds.2.2
  rw [←a.good.split] at fit
  rw [a.writing,output,←a.good.split]
  exact a.run.part (by omega) fit

theorem deleted_part (a : A.Ready K w p) :
    part w (A.input R p) (A.eraseEnd K w p) = A.deleted K w p := by
  have := g.positive
  have := K.wide
  have fit := Nat.le_trans a.good.v_bounds.2.1 a.good.v_bounds.2.2
  exact a.run.part (by omega) fit

theorem whole (a : A.Ready K w p) :
    part w (A.input R p) (A.output K w p) =
      A.deleted K w p ++ (A.frame K w p T y).writing := by
  rw [←a.deleted_part,←a.retained_part]
  exact (part_append w a.early.2.1 a.early.2.2.1).symm

theorem frame_prod (a : A.Ready K w p) (laws : Laws T) (sat : Stable T K) :
    Tape.prod T (A.frame K w p T y).emit = T.prod (part w (A.input R p) (A.output K w p)) := by
  rw [Frame.emit_prod laws,a.whole (T:=T) (y:=y),a.writing]
  change T.mul (T.mul (Frame.value T (A.initial K w p T)) _)
    (Frame.value T (A.terminal K w p T)) = _
  by_cases s : (A.plan K w p).stamp K = true
  · by_cases q : A.q ≤ K.Q₀
    · have nq := Nat.not_lt.mpr q
      simp only [initial,terminal,s,q,nq,and_self,true_and,ite_true,ite_false,
        Frame.value,laws.right,T.append]
    · have nq := Nat.lt_of_not_ge q
      simp only [initial,terminal,s,q,nq,and_self,true_and,ite_true,ite_false,
        Frame.value,laws.left,←T.append]
      exact congrArg T.prod (power_comm (A.template R) _ _)
  · simp only [initial,terminal,s,Bool.false_eq_true,false_and,ite_false,Frame.value,laws.left,laws.right]
    unfold deleted
    rw [←power_add]
    by_cases zero : (A.plan K w p).del K = 0
    · rw [zero,Nat.zero_add]
    · have small := a.good.saturation (Bool.eq_false_iff.mpr s) (Nat.pos_of_ne_zero zero)
      exact (sat _ _ _ small ((A.plan K w p).del_divides K)).symm

end Ready
end Run
end
end GSH.Mixed.Geom
