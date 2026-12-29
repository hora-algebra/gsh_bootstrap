module

public import GSH.FineSignal.Signal
public import GSH.Ordinary.Blocks

@[expose] public section

/-!
The selected phase lies in the least digit. The selected band
changes the top bias. The width of the reporting block is fixed
before either selection is made.
-/
set_option autoImplicit false
namespace GSH.FineSignal
open GSH.Ordinary Pack

abbrev Choices (m : Nat) := Fin 8 × Fin m

variable {L H : Type} {r : Int} {m : Nat}
structure Scale (L H : Type) (m : Nat) (r : Int) where
  A : Scheme L H (Choices m) r
  positive : 0<m

theorem make (owner : L → H) (l : Listed L) (h : Listed H) (d : 0<m) (p : 2≤r) :
    Nonempty (Scale L H m r) := by
  obtain ⟨a⟩ := build owner l h ((Listed.fin 8).prod (Listed.fin m)) p
  exact ⟨a,d⟩

namespace Scale
variable (S : Scale L H m r)
abbrev T := S.A.T
abbrev X := S.A.Vec

def P (_ : Scale L H m r) : Int := 10*m
noncomputable def W := S.A.tuples.W
noncomputable def Q := S.P*S.W
noncomputable def N := S.Q*26
def band (t : S.T) := (S.A.G.aux t).1
def phase (t : S.T) : Int := (S.A.G.aux t).2.val

def bias (j : Fin 8) : Int := 2+3*(j.val:Int)
theorem pp : 0<S.P := by have := S.positive;unfold P;omega
theorem wp : 0<S.W := S.A.tuples.wpos
theorem qp : 0<S.Q := Int.mul_pos S.pp S.wp
theorem np : 0<S.N := Int.mul_pos S.qp (by decide)
theorem multiple : (m:Int)∣S.P := Int.dvd_mul_left 10 _

theorem phase_bounds (t : S.T) : Digit S.P (S.phase t) := by
  have := (S.A.G.aux t).2.isLt
  unfold Digit P phase
  omega

theorem bias_bounds (j : Fin 8) : 2≤bias j ∧ bias j≤23 := by
  unfold bias
  omega

theorem order (j i : Fin 8) (h : i<j) : bias i+3≤bias j := by
  unfold bias
  omega

noncomputable def pack (x : S.X) := value S.A.tuples.base x S.A.tuples.seq
noncomputable def left (t : S.T) (x : S.X) :=
  S.phase t + S.P*S.pack x + S.Q*bias (S.band t)

noncomputable def right (t : S.T) (y : S.X) (u v : Int) :=
  u + S.P*S.pack y + S.Q*(v-bias (S.band t))

end Scale
end GSH.FineSignal
