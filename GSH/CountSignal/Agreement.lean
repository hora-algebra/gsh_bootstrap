module

public import GSH.CountSignal.Range

@[expose] public section

/-!
On genuine active agreements the right arm sees the exact
signal at the whole count. This is also true on low agreements
even though the primary may have no high group.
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


def forecast (M : Machine p D U c) (g : Pitch p) (w : M.Arm) (δ : Int) (j : X) :=
  ∃ t : M.A, w.tag=M.kit.a.onA t ∧
    M.layout.known (M.drive g) t w.piece (g.q*(M.data w.tag).n₀+δ) j

theorem Pair.signal (v : M.Pair l w) (active : M.plain w.tag=false)
    (eq : n=l.face.sum M.s w.face z)
    (count : m=g.q*n+δ+u*(g.q*M.s.period)) (small : -p.Z≤δ ∧ δ≤p.Z) (j : X) :
    M.signal g m j ↔ M.forecast g w δ j := by
  obtain ⟨t,ht⟩ := v.right.toClean.onActive active
  have left := v.piece.1
  have right := v.piece.2
  rw [ht] at left right
  have c := v.count eq
  have q : Digit p.W (n%M.s.W) := Ordinary.rem p.wp n
  have f := M.layout.same_support (M.drive g) M.fits left right
    (v.right.allowed t ht) c count (small_sum g q small) j
  rw [v.bot eq] at f
  exact ⟨fun x => ⟨t,ht,f.mp x⟩,by
    rintro ⟨t',h',a⟩
    have e : t=t' := eq_of_heq (Sigma.mk.inj (ht.symm.trans h')).2
    subst t';exact f.mpr a⟩

theorem Pair.projects (v : M.Pair l w) (active : M.plain w.tag=false)
    (eq : n=l.face.sum M.s w.face z)
    (small : -p.Z≤δ ∧ δ≤p.Z) (j : X) :
    M.signal g (g.q*n+δ) j ↔ M.forecast g w δ j :=
  v.signal active eq (u:=0) (by simp) small _

theorem Pair.lowSignal (v : M.Pair l w) (low : M.low w.tag)
    (eq : n=l.face.sum M.s w.face z)
    (small : -p.Z≤δ ∧ δ≤p.Z) (j : X) :
    M.signal g (g.q*n+δ) j ↔ M.forecast g w δ j := by
  obtain ⟨d,e,q⟩ := low
  exact v.projects (inactive q) eq small j

theorem Contact.imposed (witness : M.Contact n z (.long l) (.long w))
    (d : l.tag≠w.tag) (l₀ : M.name l.tag=.inr h) (w₀ : M.name w.tag=.inr h')
    (same : p.tag h'=p.tag h) (active : p.plain (p.tag h)=false)
    (count : m=g.q*n+δ+u*(g.q*M.s.period)) (small : -p.Z≤δ ∧ δ≤p.Z) :
    M.signal g m (p.tag h) := by
  have l₁ : M.Left l := witness.send
  have w₁ : M.Right w := witness.receive
  have x := mode_of_tag l₀ active
  have y := mode_of_tag w₀ (same.symm ▸ active)
  obtain ⟨t,f⟩ := l₁.toClean.onActive x
  obtain ⟨b,k⟩ := w₁.toClean.onActive y
  have neq : t≠b := fun e => d (f.trans ((congrArg M.kit.a.onA e).trans k.symm))
  have lhs := l₁.core
  have rhs := w₁.core
  have ban := w₁.spared
  have left := l₁.informed x
  have right := w₁.informed y
  have least := small_pair g l₁.toClean.seed.digit (M.data w.tag).positive
    w₁.toClean.seed.digit small
  rw [f] at lhs l₀
  rw [k] at rhs w₀ ban
  have v := target w₀
  rw [same] at v
  exact M.layout.distinct (M.drive g) M.fits neq (target l₀) v lhs rhs ban left right
    witness.equation count least

end Machine
end
end GSH.CountClock

