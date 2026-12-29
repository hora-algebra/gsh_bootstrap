module

public import GSH.CountSupply.Selection

@[expose] public section

/-!
The independent post-core choices are issued on every
retained index. Both arms have approved projections on
the same concrete tag.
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

namespace Selected
variable (b₀ : M.Selected n v₀ r t α β)
include b₀


theorem claim : M.claim t=M.report n := by
  rw [Machine.claim,Machine.report,←b₀.sum,M.layout.agree b₀.lhs b₀.rhs]

theorem mode : M.mode t=M.s.mode n := by
  rw [Machine.mode,b₀.data,b₀.plan.caseMode]

theorem tag : M.window.book.tag t=p.label v₀ := (M.raw t).trans (congrArg p.label b₀.name)

theorem reserved : Compare.reserved (M.window.book.tag t) (M.claim t) := by
  rw [b₀.tag,b₀.claim]
  exact b₀.plan.ready.1

theorem launch :
    ∃ x y,
      M.window.Left t (M.ticket t) (M.claim t) (M.mode t) x ∧
      M.window.Right t (M.ticket t) (M.claim t) (M.mode t) y ∧
      M.window.enc x+M.window.enc y=M.s.ask n := by
  have d := b₀.plan.card
  have g := b₀.reserved
  rw [b₀.claim] at g
  rw [←b₀.tag] at d
  have hi (h : M.s.mode n≠.ordinary) : ∃ g, M.window.book.tag t=.inr g := by
    have e := b₀.plan.valid.2 (b₀.plan.caseMode.symm ▸ h)
    rw [b₀.tag]
    cases v₀ with
    | inl u => cases e
    | inr b => exact ⟨_,rfl⟩
  rw [b₀.mode,b₀.claim,ticket,b₀.data]
  exact M.window.realize rfl d g b₀.fees hi

theorem basis : (M.data t).n₀=n%M.s.W := by
  rw [b₀.data,b₀.plan.bottom]
  rfl

theorem summands :
    Core.lower M.s (M.plain t) (M.ξ t) (M.layout.encode α) (M.floor t)+
    Core.upper M.s (M.plain t) (M.η t) (M.layout.encode β) (Core.neut M.s n-M.floor t)
      =M.s.weight n := by
  have e : M.η t=n%M.s.W-M.ξ t := by
    rw [←b₀.basis]
  rw [e]
  exact M.core.aligned _ _ b₀.sum (by omega)

omit b₀ in
theorem shift :
    Digit 1000 (M.floor t+(Core.neut M.s n-M.floor t)) := by
  rw [show M.floor t+(Core.neut M.s n-M.floor t)=Core.neut M.s n by omega]
  exact Core.neutral _

theorem fstamp : M.far t=Marks.farAt M.s.Z (M.s.fold n) := by
  rw [far,b₀.data,b₀.plan.turn]

end Selected

theorem Supply.pick {P Q : M.T → Prop} {k : Nat} (h : M.Supply P)
    (e : Mix.Small Q k) (enough : 9+k<c) : ∃ t, P t ∧ ¬Q t := by
  obtain ⟨f,u,m⟩ := h
  have s : Mix.Small (fun i => Q (f i)) k := e.inverse f (fun _ q => q)
    (fun i j _ _ => u i j)
  obtain ⟨i,_,d⟩ := (m.or s).avoid (Count.fin_nd c) (by simpa)
  exact ⟨f i,byContradiction (fun v => d (.inl v)),fun v => d (.inr v)⟩

theorem Supply.first {P : M.T → Prop} (h : M.Supply P)
    (enough : 9<c) : ∃ t, P t := by
  obtain ⟨f,u,m⟩ := h
  obtain ⟨i,_,d⟩ := m.avoid (Count.fin_nd c) (by simpa)
  exact ⟨f i,byContradiction d⟩

end Machine
end
end GSH.CountClock

