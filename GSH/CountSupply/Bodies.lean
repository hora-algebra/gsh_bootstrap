module

public import GSH.CountSupply.Closure

@[expose] public section

/-!
From a pair of retained signed decompositions construct the
entire physical arms with any desired tops.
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
variable {r : Ticket p D U} {i : Fin 2} {k : Fin c}
    {α β : M.Piece} {x₀ y₀ : M.Vector}


def lead (M : Machine p D U c) (t : M.T) (α : M.Piece) :=
  Core.lower M.s (M.plain t) (M.ξ t) (M.layout.encode α) (M.floor t)

def sender (M : Machine p D U c) (n : Int) (t : M.T) (α : M.Piece) (x : M.Vector) (μ : Int) : M.Arm :=
  ⟨t,α,x,M.s.front n (M.lead t α) (M.window.enc x) μ,0⟩

def receiver (M : Machine p D U c) (n : Int) (t : M.T) (α β : M.Piece)
    (y : M.Vector) (ν : Int) : M.Arm :=
  ⟨t,β,y,M.s.back n (M.s.weight n-M.lead t α) (M.window.enc y) ν,Core.neut M.s n-M.floor t⟩

structure Issued (M : Machine p D U c) (n : Int) (v : Name D E H)
    (r : Ticket p D U) (t : M.T) (α β : M.Piece) (x y : M.Vector) : Prop
    extends M.Selected n v r t α β where
  west : M.window.Left t (M.ticket t) (M.claim t) (M.mode t) x
  east : M.window.Right t (M.ticket t) (M.claim t) (M.mode t) y
  cells : M.window.enc x+M.window.enc y=M.s.ask n

theorem Script.readyAt (k : M.Script n v₀ r) :
    M.Supply (fun t => ∃ α β x y, M.Issued n v₀ r t α β x y) := by
  apply k.selection.mono
  rintro t ⟨α,β,e⟩
  obtain ⟨x,y,l,w,s⟩ := e.launch
  exact ⟨α,β,x,y,e,l,w,s⟩

namespace Issued
variable (r₀ : M.Issued n v₀ r t α β x₀ y₀)
include r₀

theorem tail (ν : Int) :
    (M.receiver n t α β y₀ ν).face.u=M.tail (M.receiver n t α β y₀ ν) := by
  have h := r₀.toSelected.summands
  have k : M.lead t α+
      Core.upper M.s (M.plain t) (M.η t) (M.layout.encode β) (Core.neut M.s n-M.floor t)
      =M.s.weight n := h
  change M.s.weight n-M.lead t α=
      Core.upper M.s (M.plain t) (M.η t) (M.layout.encode β) (Core.neut M.s n-M.floor t)
  omega

theorem low_lead (v : M.low t) :
    100*M.s.C≤M.lead t α ∧ M.lead t α<101*M.s.C := by
  obtain ⟨u,w⟩ := M.layout.lower_bound r₀.lhs
  obtain ⟨d,e,a⟩ := v
  rw [lead,floor,a]
  exact M.core.normal r₀.clean.seed u w

theorem high_lead (v : M.shifted t) :
    Digit M.s.C (M.lead t α) := by
  obtain ⟨u,w⟩ := M.layout.lower_bound r₀.lhs
  obtain ⟨h,a⟩ := v
  rw [lead,floor,a]
  exact M.core.strict r₀.clean.seed u w

end Issued
end Machine
end
end GSH.CountClock

