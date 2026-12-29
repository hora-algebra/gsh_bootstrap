module

public import GSH.CountSignal.Check

@[expose] public section

/-!
The complete additional instruction. Eligibility is a test on
a concrete high label, so it can also incorporate the prefix
selector. Neither side of a forced disagreement needs to
supply an agreement claim at the low level.
-/
set_option autoImplicit false
namespace GSH.CountClock
noncomputable section
open Classical Counter
variable {D E H X U : Type} {c : Nat}
    {n m u v w x y z q a b ξ η : Int}
variable {p : Plan E H X} {v₀ : Name D E H}
    {d : D} {e : E} {h : H} {j : X}

namespace Machine
variable (M : Machine p D U c)
    {t t' : M.T}
variable {M} {l l' w w' : M.Arm}
variable {g : Pitch p} {δ r g₀ s₀ a₀ p₀ c₀ ℓ χ e₀ : Int} {h' : H}

variable {s t : Screen} {test : X → Prop} {L : Lists}

def authorized (p : Plan E H X) (s t : Screen) (test : X → Prop) (j : X) :=
  p.plain j=false ∧ s.permits (p.informed j).1 (p.informed j).2 ∧
    t.permits (p.informed j).1 (p.informed j).2 ∧ test j

def eligible (M : Machine p D U c) (g : Pitch p) (n : Int)
    (s t : Screen) (test : X → Prop) (j : X) :=
  M.signal g n j ∧ authorized p s t test j

def decideJ (R : X → Prop) : Option X :=
  if b : ∃ j, R j then some (choose b) else none

def action (M : Machine p D U c) (g : Pitch p) (n : Int)
    (s t : Screen) (test : X → Prop) :=
  decideJ (M.eligible g n s t test)

theorem defined {R : X → Prop} (u : ∀ i j, R i → R j → i=j) :
    decideJ R=some j ↔ R j := by
  unfold decideJ
  split
  · rename_i pos
    have e := choose_spec pos
    exact ⟨fun h => Option.some.inj h ▸ e,
      fun a => congrArg some (u _ _ e a)⟩
  · rename_i neg
    exact ⟨by simp,fun a => False.elim (neg ⟨j,a⟩)⟩

theorem unavailable {R : X → Prop} (k : ∀ i, ¬R i) :
    decideJ R=none := dite_eq_right (by rintro ⟨i,a⟩;exact k i a)

theorem selects :
    M.action g n s t test=some j ↔ M.eligible g n s t test j :=
  defined (fun _ _ x y => M.one g x.1 y.1)

theorem coarse (e : M.transport g n m s.src)
    (v : M.sufficient g m s.tgt s.marks) :
    M.action g n s t test=none :=
  unavailable (fun _ u => excluded e v u.1 u.2.2.1)

theorem fine (e : M.transport g n m none) (v : M.sufficient g m none L) :
    M.action g n s (.fine L) test=none :=
  unavailable (fun _ u => fine_excluded e v u.1 u.2.2.2.1)

theorem Contact.direct (witness : M.Contact n z (.long l) (.long w))
    (d : l.tag≠w.tag) (l₀ : M.name l.tag=.inr h) (w₀ : M.name w.tag=.inr h')
    (same : p.tag h'=p.tag h) (pass : authorized p s t test (p.tag h))
    (count : m=g.q*n+δ+u*(g.q*M.s.period)) (small : -p.Z≤δ ∧ δ≤p.Z) :
    M.action g m s t test=some (p.tag h) :=
  selects.mpr ⟨witness.imposed d l₀ w₀ same pass.1 count small,pass⟩

theorem Pair.answerJ (v : M.Pair l w) (active : M.plain w.tag=false)
    (eq : n=l.face.sum M.s w.face z)
    (count : m=g.q*n+δ+u*(g.q*M.s.period)) (small : -p.Z≤δ ∧ δ≤p.Z) :
    M.action g m s t test=decideJ (fun j =>
      M.forecast g w δ j ∧ authorized p s t test j) := by
  unfold action
  apply congrArg decideJ
  funext i
  exact propext (and_congr (v.signal active eq count small i) Iff.rfl)

theorem action_equal (e : M.view g n=M.view g m) :
    M.action g n s t test=M.action g m s t test := by
  unfold action eligible signal
  rw [e]

theorem Placement.answerJ (v : M.Placement g l h p₀ a₀ e₀ c₀ ℓ χ)
    (plain : p.plain (p.tag h)=true) (r s₀ : Int) :
    M.action g (r-s₀) s t test=M.action g (r-(s₀+e₀)) s t test := by
  apply action_equal
  exact (congrArg (M.view g) (show r-s₀=r-(s₀+e₀)+e₀ by omega)).trans
    ((v.calibrated plain).2 _)

theorem Placement.vacant (v : M.Placement g l h p₀ a₀ e₀ c₀ ℓ χ)
    (small : -p.Z≤χ-(s₀-ℓ) ∧ χ-(s₀-ℓ)≤p.Z)
    (unshift : -p.Z≤a₀-(s₀-p₀) ∧ a₀-(s₀-p₀)≤p.Z)
    (near : -p.Z≤r-c₀ ∧ r-c₀≤p.Z) :
    M.action g (r-s₀) s t test=none := by
  cases y : p.plain (p.tag h)
  · exact unavailable (fun i z => v.terminal y small near i z.1)
  · rw [v.answerJ y r s₀]
    have := length g
    have := v.cut
    have := p.bottom.xn
    exact unavailable (fun i z => M.no_short g (by omega) (by omega) i z.1)

theorem absent (M : Machine p D U c) (g : Pitch p) (h : -p.Z≤n ∧ n≤p.Z)
    (s t : Screen) (test : X → Prop) : M.action g n s t test=none := by
  have := length g
  have := p.bottom.xn
  exact unavailable (fun i z => M.no_short g (by omega) (by omega) i z.1)

end Machine
end
end GSH.CountClock

