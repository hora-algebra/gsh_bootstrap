module

public import GSH.Mainstay.Copies
public import GSH.Mixed.Lookup

@[expose] public section

/-!
The lookup table for the eventual observer may use any
prior modulus dividing the reporting level. All fields of
its bounded index agree, including the incidence override.
-/
set_option autoImplicit false
namespace GSH.Fixture
open Mixed Mixed.Geom Avoider
variable {A M V D : Type} {g : RawScale} {R : Raw A g} {K : Control R}
    {a b i j d : Nat} {F G H : Run A} {u v : Word A} {p q : Geom.Prior}
    {T : Action A M V}

open Cold
variable {p₁ p₂ : Geom.Plan}

namespace Controls
variable (h : Controls K d p₁ p₂) (Y : Meter K)
include h

theorem tiny (small : Y.cut<d) : Y.tiny p₁.n=Y.tiny p₂.n := by
  unfold Meter.tiny
  by_cases e : p₁.n%g.period≤Y.cut
  · have w := (h.narrow _ (Nat.lt_of_le_of_lt e small)).mp rfl
    rw [w]
  · have f : ¬p₂.n%g.period≤Y.cut := by
      intro a
      have w := (h.narrow _ (Nat.lt_of_le_of_lt a small)).mpr rfl
      exact e (w.symm ▸ a)
    rw [ite_eq_right e,ite_eq_right f]

theorem code (div : Y.m∣d) (eq : p₁.n%d=p₂.n%d) : Y.code p₁=Y.code p₂ := by
  have lo : Y.cut<d := Nat.lt_of_lt_of_le Y.short
    (Nat.le_of_dvd (by have := h.large;omega) div)
  have sig : Meter.sign K p₁=Meter.sign K p₂ := by
    simp only [Meter.sign,h.pitch,h.left,h.near,h.end₁,h.end₂,h.flags,h.trim]
  have z : p₁.n%Y.m=p₂.n%Y.m := by
    rw [←Nat.mod_mod_of_dvd p₁.n div,eq,Nat.mod_mod_of_dvd _ div]
  unfold Meter.code
  exact Prod.ext sig (Prod.ext (Fin.ext z)
    (congrArg (Option.map (Geom.clamp Y.cut)) (h.tiny Y lo)))

end Controls
end GSH.Fixture

