module

public import GSH.CountClock.Table

@[expose] public section

/-!
On every low agreement all the observations of §9.8 are
stable with the right arm fixed. The actual second left may
have different prices, digit choices and top coefficient.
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

namespace Pair
variable (r : M.Pair l w) (eq : n=l.face.sum M.s w.face z)
include r eq


theorem checksum (low : M.low w.tag) :
    M.s.check n=w.face.shifted M.s%M.s.Q := by
  have l := r.legal
  rw [r.right.toClean.ordinary low] at l
  rw [eq];exact l.exact _ (by decide)

theorem ends :
    (M.core.floorEdge n ↔ (M.layout.record w.tag w.piece).first) ∧
    (M.core.roofEdge n ↔ (M.layout.record w.tag w.piece).last M.layout.sizes) := by
  rw [Core.floorEdge,Core.roofEdge,r.count eq]
  exact M.layout.endpoints r.piece.1 r.piece.2

theorem views (low : M.low w.tag)
    (r' : M.Pair l' w) (eq' : m=l'.face.sum M.s w.face u) :
    M.core.Views M.window.P n m := by
  obtain ⟨d,e,h⟩ := low
  exact ⟨(r.bot eq).trans (r'.bot eq').symm,
    (r.neutral eq).trans (r'.neutral eq').symm,
    (r.ends eq).1.trans (r'.ends eq').1.symm,(r.ends eq).2.trans (r'.ends eq').2.symm,
    (r.checksum eq ⟨d,e,h⟩).trans (r'.checksum eq' ⟨d,e,h⟩).symm,
    (r.initial eq h).trans (r'.initial eq' h).symm,
    (r.maximum eq h).trans (r'.maximum eq' h).symm,
    (r.stage eq).trans (r'.stage eq').symm⟩

theorem tiny (low : M.low w.tag) (r' : M.Pair l' w)
    (eq' : m=l'.face.sum M.s w.face u) (lo : 0≤v) (hi : v<p.W) :
    n%M.s.period=v ↔ m%M.s.period=v :=
  (r.views eq low r' eq').tiny lo hi

theorem offsets (low : M.low w.tag) (r' : M.Pair l' w)
    (eq' : m=l'.face.sum M.s w.face u) (lo : -p.W<v) (hi : v<p.W) :
    M.window.gate M.s (n+v) ↔ M.window.gate M.s (m+v) :=
  M.window.gate_eq rfl (r.views eq low r' eq') lo hi

theorem long (low : M.low w.tag) (pad : 0≤z) :
    200≤M.s.theta n := by
  obtain ⟨d,e,h⟩ := low
  have k := r.legal
  rw [r.right.toClean.ordinary ⟨d,e,h⟩] at k
  have a := r.left.direct d e (by rw [r.same];exact h)
  rw [r.same] at a
  rw [eq];exact k.low_top a (r.right.direct _ _ h) pad

theorem stage_le (v : M.shifted w.tag) (ordinary : M.mode w.tag=.ordinary) :
    M.s.stage n=w.face.top := by
  obtain ⟨h,f⟩ := v
  have u := r.left.high h (by rw [r.same];exact f)
  rw [r.same] at u
  rw [eq,r.legal.high_top u (r.right.high _ f),ite_eq_left ordinary]

end Pair
end Machine
end
end GSH.CountClock

