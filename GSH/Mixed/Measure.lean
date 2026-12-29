module

public import GSH.Mixed.Bands

@[expose] public section

/-!
General counting over a marked interval in a projected tape.
The count ranges over literal coordinates only. In particular,
a column of touching zero operations contributes no cost.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Avoider
open scoped Classical
noncomputable section
universe u
variable {A : Type} {X : Sort u} {α M D : Type} {d : Nat}

theorem Bilateral.include_right {f : List A → List A → X}
    (h : Bilateral f) (a : A) : Bilateral (fun p t => f p (a::t)) := by
  obtain ⟨C,q⟩ := h
  exact ⟨C,fun _ _ _ _ e b => q e (congrArg (C.add a) b)⟩

theorem Probe.now {f : Tape α M D d → Nat → X} (h : Probe f) :
    Bilateral (fun x y => f (x++y) (Tape.letters x).length) := by
  simpa only [Tape.width,Int.add_zero,Int.toNat_natCast] using h 0

variable (p : Tape α M D d → Nat → Prop)

def measure (t : Tape α M D d) : Nat → Nat
  | 0 => 0
  | n+1 => measure t n + if p t n then 1 else 0

def shade (x : Tape α M D d) (a : Symbol α M D d) (z : Tape α M D d) :=
  if a.literal.isSome ∧ p (x++a::z) (Tape.letters x).length then [()] else []

theorem measure_step (x : Tape α M D d) (a : Symbol α M D d) (z : Tape α M D d) :
    measure p (x++a::z) (Tape.letters (x++[a])).length =
      measure p (x++a::z) (Tape.letters x).length+(shade p x a z).length := by
  cases a <;> simp [Tape.letters,List.filterMap_cons,Symbol.literal,measure,shade]
  split <;> rfl

theorem measure_between (x y z : Tape α M D d) :
    measure p (x++y++z) (Tape.letters (x++y)).length =
      measure p (x++y++z) (Tape.letters x).length+(band (shade p) x y z).length := by
  induction y generalizing x with
  | nil => simp [band]
  | cons a y ih =>
    rw [List.append_cons,ih,band,List.length_append]
    have eq := measure_step p x a (y++z)
    rw [List.append_cons,←List.append_assoc (x++[a])] at eq
    rw [eq,Nat.add_assoc]

theorem measured {p : Tape α M D d → Nat → Prop} (h : Probe p)
    (ha : Listed (Symbol α M D d)) (n : Nat) :
    Tri (fun x y z =>
      min n (measure p (x++y++z) (Tape.letters (x++y)).length -
        measure p (x++y++z) (Tape.letters x).length)) := by
  have ok : Bilateral (fun x y a => shade p x a y) := by
    apply Bilateral.families ha
    intro a
    exact (h.now.include_right a).map
      (fun b => if a.literal.isSome ∧ b then [()] else [])
  simp only [measure_between,Nat.add_sub_cancel_left]
  exact tri_band ok (Observable.cap n)

end
end GSH.Mixed.Cold
