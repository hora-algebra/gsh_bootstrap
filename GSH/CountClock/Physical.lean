module

public import GSH.CountClock.Same

@[expose] public section

/-! Reading all low-level components on a matched contact. -/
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

namespace Pair
variable (r : M.Pair l w) (eq : n=l.face.sum M.s w.face z)
include r eq


theorem count : M.core.limb n=M.layout.encode l.piece+M.layout.encode w.piece := by
  have low : liftL (M.plain w.tag) M.s.W (M.ξ w.tag)+liftR (M.plain w.tag) M.s.W (M.η w.tag)=
      (M.data w.tag).n₀ :=
    Seed.sum _ _ _ _
  have e : Digit M.s.W (M.data w.tag).n₀ := (M.data w.tag).positive
  have f := (M.layout.pair r.piece.1 r.piece.2).1
  rw [eq,M.core.read _ _ _ r.head r.right.amount,low,Int.ediv_eq_zero_of_lt e.1 e.2,
    Int.add_zero]
  exact Int.emod_eq_of_lt f.1 f.2

theorem bot : n%M.s.W=(M.data w.tag).n₀ := by
  have f := M.core.recombine n
  have v := r.legal.weight z
  rw [←eq,r.sum] at v
  rw [v,r.count eq] at f
  have d : n%M.s.W%M.s.W=(M.data w.tag).n₀%M.s.W := by
    have q := congrArg (fun a => a%M.s.W) f
    rw [←M.core.identity,Int.mul_assoc,Int.add_mul_emod_self_left,
      Int.add_mul_emod_self_left,Int.mul_assoc,Int.add_mul_emod_self_left,
      Int.add_mul_emod_self_left] at q
    exact q
  rw [Int.emod_emod] at d
  exact d.trans (M.data w.tag).reduced

theorem neutral : Core.neut M.s n=M.floor w.tag+w.nudge := by
  have f := M.core.recombine n
  have v := r.legal.weight z
  rw [←eq,r.sum] at v
  rw [v,r.count eq,r.bot eq] at f
  exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt M.s.cp) (by omega)

theorem truth : M.report n=M.claim w.tag := by
  unfold report claim
  rw [r.count eq,M.layout.agree r.piece.1 r.piece.2]

theorem decision :
    M.decision n=M.window.known (M.ticket w.tag) (M.claim w.tag) (M.mode w.tag) := by
  rw [Machine.decision,r.truth eq]
  exact M.window.correct rfl r.low r.right.localize r.left.comp r.right.comp eq r.legal

theorem maximum (low : M.name w.tag=.inl (d,e)) :
    M.s.comparison n=M.s.J-1 ↔ Compare.fullCard (M.ticket w.tag) := by
  have v := r.low
  have u := r.right.localize
  have h := r.legal
  rw [r.right.toClean.ordinary ⟨d,e,low⟩] at v u h
  exact M.window.maximal rfl v u (by rw [M.raw,low];rfl) r.left.comp r.right.comp eq h

theorem initial (low : M.name w.tag=.inl (d,e)) :
    M.s.comparison n%M.window.P=M.window.initial w.tag (M.ticket w.tag) w.digits := by
  have v := r.low
  have u := r.right.localize
  have h := r.legal
  rw [r.right.toClean.ordinary ⟨d,e,low⟩] at v u h
  exact M.window.initial_read rfl v u (d:=d) (e:=e) (by rw [M.raw,low];rfl)
    r.left.comp r.right.comp eq h

end Pair
end Machine
end
end GSH.CountClock

