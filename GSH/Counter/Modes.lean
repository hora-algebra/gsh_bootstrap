module

public import GSH.Counter.Sums

@[expose] public section

/-!
A diagonal agrees on the mode and the ordinary total of its
chosen comparison digits. These are enough for the bounded
checks at a true count. Auxiliary fields never include a value
depending on the size of a concrete core or its order C.
-/
set_option autoImplicit false
namespace GSH.Counter
variable {A D E H : Type} {s : Scale}
    {x y z n m a b u v t r k ξ η : Int}


inductive Mode where
  | ordinary
  | borrow
  | tiny
deriving DecidableEq, Repr

namespace Face
variable {f g : Face} {m₀ : Mode}

def shifted (s : Scale) (g : Face) := g.a-10*g.u-s.Q/2
def leftOK (m₀ : Mode) (f : Face) :=
  match m₀ with
  | .ordinary => f.a=10*f.u
  | .borrow => f.a=10*f.u ∧ f.l=0 ∧ f.top=0
  | .tiny => f.a=0 ∧ f.l=0 ∧ f.top=0

def rightOK (s : Scale) (m₀ : Mode) (g : Face) :=
  match m₀ with
  | .ordinary => Digit s.Q (g.shifted s)
  | .borrow => -s.Q≤g.shifted s ∧ g.shifted s<0 ∧ g.l=0 ∧ g.top=0
  | .tiny => g.a<10*s.C ∧ g.l=0 ∧ g.top=0

structure Match (s : Scale) (m₀ : Mode) (f g : Face) : Prop where
  le : f.L s
  ri : g.R s
  bot : Digit s.M (f.u+g.u)
  comp : Digit s.J (f.l+g.l)
  left : f.leftOK m₀
  right : g.rightOK s m₀

namespace Match
variable (h : Match s m₀ f g)
include h

theorem weight (z : Int) :
    s.weight (f.sum s g z)=f.u+g.u := by
  rw [Face.weight,Int.emod_eq_of_lt h.bot.1 h.bot.2]

theorem drum :
    f.drum s g=f.a+g.a-10*(f.u+g.u)-s.Q/2 := by
  rw [Face.drum,carry,Int.emod_eq_of_lt h.bot.1 h.bot.2,Int.ediv_eq_zero_of_lt h.bot.1 h.bot.2]
  omega

theorem small :
    f.drum s g/s.Q=if m₀=.ordinary then 0 else -1 := by
  rw [h.drum]
  have h₁ := h.left
  have h₂ := h.right
  have h₃ := h.ri.nonneg
  obtain ⟨u,v⟩ := h.bot
  have := s.gate.high
  have := s.gate.middle
  have := s.cp
  cases m₀ <;> simp [leftOK,rightOK,shifted,Digit] at *
  · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  · apply Int.le_antisymm
    · rw [Int.ediv_le_iff_le_mul s.qp]; omega
    · rw [Int.le_ediv_iff_mul_le s.qp]; omega
  · apply Int.le_antisymm
    · rw [Int.ediv_le_iff_le_mul s.qp]; omega
    · rw [Int.le_ediv_iff_mul_le s.qp]; omega

theorem top (z : Int) :
    s.theta (f.sum s g z)=if m₀=.ordinary then f.group s g z else z*s.Z-1 := by
  rw [Face.theta,h.small]
  split
  · rw [Int.zero_add,Int.ediv_eq_zero_of_lt h.comp.1 h.comp.2,Int.zero_add]
  · rename_i e
    have h₁ := h.left
    have h₂ := h.right
    have : (-1:Int)/s.J= -1 := by
      have := s.jp
      apply Int.le_antisymm
      · rw [Int.ediv_le_iff_le_mul s.compPos]; omega
      · rw [Int.le_ediv_iff_mul_le s.compPos]; omega
    unfold group
    cases m₀ <;> simp [leftOK,rightOK] at *
    all_goals
      rw [show f.l+g.l=0 by omega,Int.add_zero,this]
      omega

theorem comp_tot (z : Int) :
    s.comparison (f.sum s g z)=if m₀=.ordinary then f.l+g.l else s.J-1 := by
  rw [Face.comparison,h.small]
  split
  · rw [Int.zero_add,Int.emod_eq_of_lt h.comp.1 h.comp.2]
  · rename_i e
    have h₁ := h.left
    have h₂ := h.right
    have : (-1:Int)%s.J=s.J-1 := by
      have := s.jp
      exact (Int.ediv_emod_unique (a := -1) (b := s.J) (q := -1) (r := s.J-1) s.compPos).mpr
        ⟨by omega, by omega, by omega⟩ |>.2
    cases m₀ <;> simp [leftOK,rightOK] at *
    all_goals
      rw [show f.l+g.l=0 by omega,Int.add_zero,this]

theorem exact (z : Int) (e : m₀≠.tiny) :
    s.check (f.sum s g z)=g.shifted s%s.Q := by
  have h₁ := h.left
  rw [Face.check,h.drum]
  congr 1
  unfold shifted
  cases m₀ <;> simp [leftOK] at * <;> omega

end Match
end Face
end GSH.Counter

