module

public import GSH.CountClock.Machine

@[expose] public section

/-!
The hypotheses of the two unilateral tests. The only shared
object in an agreement is its concrete tag. A right carries
one further signed summand of the neutral digit.
-/
set_option autoImplicit false
namespace GSH.CountClock
noncomputable section
open Classical Counter
variable {D E H X U : Type} {c : Nat}
    {n m u v w x y z q a b : Int}
variable {p : Plan E H X} {v₀ : Name D E H}
    {d : D} {e : E} {h : H} {j : X}

namespace Machine
variable (M : Machine p D U c)
    {t t' : M.T} {r : Ticket p D U}


structure Arm (M : Machine p D U c) where
  tag : M.T
  piece : M.Piece
  digits : M.Vector
  face : Face
  nudge : Int

variable {l w : M.Arm}

abbrev ξ (t : M.T) := (M.data t).first
abbrev η (t : M.T) := (M.data t).last
abbrev ticket (t : M.T) := (M.data t).card
abbrev plain (t : M.T) := p.passive (M.name t)
abbrev mode (t : M.T) := (M.data t).mode
abbrev far (t : M.T) := (M.data t).far
abbrev floor (t : M.T) := Plan.neutral (M.name t)

def head (l : M.Arm) :=
  Core.lower M.s (M.plain l.tag) (M.ξ l.tag) (M.layout.encode l.piece) (M.floor l.tag)
def tail (w : M.Arm) :=
  Core.upper M.s (M.plain w.tag) (M.η w.tag) (M.layout.encode w.piece) w.nudge

structure Clean (M : Machine p D U c) (t : M.T) : Prop where
  good : (M.data t).ok (M.name t)
  stage : t.1=p.stage (M.name t)
  allowed : ∀ u, t=M.kit.a.onA u → Ledger.Layout.allowed (p:=M.kit.p) u

structure Left (M : Machine p D U c) (l : M.Arm) : Prop extends M.Clean l.tag where
  core : M.layout.Left l.tag l.piece
  localize : M.window.Left l.tag (M.ticket l.tag) (M.claim l.tag) (M.mode l.tag) l.digits
  amount : l.face.u=M.head l
  comp : M.window.enc l.digits=l.face.l
  direct : ∀ d e, M.name l.tag=.inl (d,e) →
    l.face.U M.s M.stamps l.tag (M.far l.tag)
  upper : ∀ d e, M.name l.tag=.inl (d,e) → M.far l.tag=false →
    capped l.face.top=(M.data l.tag).cap.val
  high : ∀ h, M.name l.tag=.inr h → l.face.HighL M.s (M.mode l.tag)

structure Right (M : Machine p D U c) (w : M.Arm) : Prop extends M.Clean w.tag where
  core : M.layout.Right w.tag w.piece
  spared : ¬M.layout.banned w.tag w.piece
  localize : M.window.Right w.tag (M.ticket w.tag) (M.claim w.tag) (M.mode w.tag) w.digits
  amount : w.face.u=M.tail w
  comp : M.window.enc w.digits=w.face.l
  neutral : Digit 1000 (M.floor w.tag+w.nudge)
  direct : ∀ d e, M.name w.tag=.inl (d,e) →
    w.face.V M.s M.stamps w.tag (M.far w.tag)
  high : ∀ h, M.name w.tag=.inr h →
    w.face.HighR M.s (p.plain (p.tag h)) (M.mode w.tag)

def low (t : M.T) : Prop := ∃ d e, M.name t=.inl (d,e)
def shifted (t : M.T) : Prop := ∃ h, M.name t=.inr h

theorem cases' (t : M.T) : M.low t ∨ M.shifted t := by
  cases h : M.name t with
  | inl v => exact Or.inl ⟨v.1,v.2,h⟩
  | inr v => exact Or.inr ⟨v,h⟩

variable {M}
theorem Clean.seed (e : M.Clean t) :
    Seed (M.plain t) M.s.W (M.data t).core.val (M.ξ t) := (M.data t).seed_ok e.good
theorem Clean.seed_nonneg (e : M.Clean t) : 0≤M.ξ t := e.seed.digit.1

theorem Clean.ordinary (e : M.Clean t) (k : M.low t) : M.mode t=.ordinary := by
  apply byContradiction
  intro n
  have q := e.good.2 n
  obtain ⟨d,f,o⟩ := k
  rw [o] at q
  cases q

theorem Clean.shift (e : M.Clean t) (h' : M.name t=.inr h) :
    p.priority h (M.ξ t) ∧ p.Y<M.η t%p.bottom.T := by
  have r := e.good.1.2
  rw [h'] at r
  exact r

theorem Clean.low (g : M.Clean t) (l : M.name t=.inl (d,e)) :
    M.ξ t%p.bottom.T=0 ∧ M.η t%p.bottom.codeMod=0 ∧ M.η t%p.bottom.T=p.vcode e := by
  have r := g.good.1.2
  rw [l] at r
  exact r

theorem Left.bound (u : M.Left l) : l.face.L M.s := by
  rcases M.cases' l.tag with ⟨d,e,h⟩|⟨h,k⟩
  · exact (u.direct d e h).toL
  · exact (u.high h k).toL

theorem Right.bound (u : M.Right w) : w.face.R M.s := by
  rcases M.cases' w.tag with ⟨d,e,h⟩|⟨h,k⟩
  · exact (u.direct d e h).toR
  · exact (u.high h k).toR

theorem Left.top (u : M.Left l) : 0≤l.face.top := by
  rcases M.cases' l.tag with ⟨d,e,h⟩|⟨h,k⟩
  · exact Int.le_trans (by decide) (u.direct d e h).top.1
  · rw [(u.high h k).zero];exact Int.le_refl _

theorem Right.top (u : M.Right w) : 0≤w.face.top := by
  rcases M.cases' w.tag with ⟨d,e,h⟩|⟨h,k⟩
  · exact Int.le_trans (by decide) (u.direct d e h).top.1
  · exact (u.high h k).top.1

end Machine
end
end GSH.CountClock

