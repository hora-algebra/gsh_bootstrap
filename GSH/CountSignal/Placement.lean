module

public import GSH.CountSignal.Agreement

@[expose] public section

/-!
Writing the actual placement as a nominal position plus its
full physical lift. In particular no reduced lift is used in
the passive compensator.
-/
set_option autoImplicit false
namespace GSH.CountClock
noncomputable section
open Classical Counter
variable {D E H X U : Type} {c : Nat}
    {n m u w x y z q a b ξ η : Int}
variable {p : Plan E H X} {v₀ : Name D E H}
    {d : D} {e : E} {h : H} {j : X}

namespace Machine
variable (M : Machine p D U c)
    {t t' : M.T}
variable {M} {l l' w w' : M.Arm}
variable {g : Pitch p} {δ r g₀ s₀ a₀ p₀ c₀ ℓ χ e₀ : Int} {h' : H}


structure Placement (M : Machine p D U c) (g : Pitch p) (l : M.Arm) (h : H)
    (p₀ a₀ e₀ c₀ ℓ χ : Int) : Prop where
  valid : M.Left l
  high : M.name l.tag=.inr h
  period : p.pitch h=g.q
  offset : p.offset h=χ-(p₀-ℓ+a₀)
  cut : c₀=p₀+a₀+e₀
  measured : p₀+a₀+e₀=ℓ+g.q*l.face.age M.s+χ

namespace Placement
variable (v : M.Placement g l h p₀ a₀ e₀ c₀ ℓ χ)
include v

theorem calibrated (plain : p.plain (p.tag h)=true) :
    (∃ i, e₀=i*M.layout.sizes.B) ∧ (∀ u, M.view g (u+e₀)=M.view g u) := by
  have q := (state v.high).trans plain
  obtain ⟨t,e⟩ := v.valid.toClean.onPlain q
  have a := v.valid.core
  have b := v.valid.toClean
  have c := v.high
  rw [e] at a b c
  have z := pad c b
  rw [Plan.adjust,v.period,v.offset,←e] at z
  have l₀ := v.valid.idle q
  exact M.layout.literal (d:=M.drive g) M.fits a l₀ v.measured
    (by rw [e] at z ⊢;rw [Int.add_sub_assoc]; exact z)

theorem ordinary (plain : p.plain (p.tag h)=true)
    (small : -p.Z≤a₀-(s₀-p₀) ∧ a₀-(s₀-p₀)≤p.Z)
    (r : Int) (k : Group) : M.link g (r-s₀) (r-c₀) k := by
  obtain ⟨j,z⟩ := (v.calibrated plain).1
  exact M.static g v.cut z (by have := length g;have := p.bottom.xn;omega) k

theorem active (live : p.plain (p.tag h)=false)
    (small : -p.Z≤χ-(s₀-ℓ) ∧ χ-(s₀-ℓ)≤p.Z)
    (r : Int) {k : Group} (away : k≠(p.informed (p.tag h)).1) :
    M.link g (r-s₀) (r-c₀) k := by
  have q := mode_of_tag v.high live
  obtain ⟨t,e⟩ := v.valid.toClean.onActive q
  have a := v.valid.core
  have c := v.high
  rw [e] at a c
  have f (x : X) (e : M.kit.p.role (M.kit.a.onA t)=some x) : k≠M.kit.p.group x := by
    rw [M.kit.p.active,target c] at e
    rw [←Option.some.inj e,M.kit.group]
    exact away
  exact M.layout.moved_link (M.drive g) M.fits a (v.valid.informed q) v.cut v.measured
    (nominal g v.valid.toClean.seed.digit small) r f

theorem terminal (live : p.plain (p.tag h)=false)
    (small : -p.Z≤χ-(s₀-ℓ) ∧ χ-(s₀-ℓ)≤p.Z)
    (near : -p.Z≤r-c₀ ∧ r-c₀≤p.Z)
    (j : X) : ¬M.signal g (r-s₀) j := by
  have q := mode_of_tag v.high live
  obtain ⟨t,e⟩ := v.valid.toClean.onActive q
  have a := v.valid.core
  rw [e] at a
  exact M.layout.terminal (M.drive g) M.fits a (v.valid.informed q) v.cut v.measured
    (shallow g v.valid.toClean.seed.digit small near) j

end Placement
end Machine
end
end GSH.CountClock

