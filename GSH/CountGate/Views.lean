module

public import GSH.CountGate.Acceptance

@[expose] public section

/-!
The test on a hypothetical small terminal can be evaluated
through any genuine low matched alternative of sect. 9.8.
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

open Mix
variable {i f : X} {g : Group}


theorem trigger_eq (d : M.core.Views M.window.P n m)
    (l : -p.W<u) (h : u<p.W) :
    M.trigger (n+u) i ↔ M.trigger (m+u) i := by
  have e := Carry.Close.of_eq_mod (Residues.down (Residues.congr_add d.bot (rfl (a:=u%M.s.W))) p.td)
  refine and_congr ?_ (M.window.gate_eq rfl d l h)
  exact ⟨fun q => by simpa only [Int.zero_add] using e.symm.trans q,
    fun q => by simpa only [Int.zero_add] using e.trans q⟩

theorem Pair.trigger_eq (r : M.Pair l w)
    (eq : n=Face.sum M.s l.face w.face z) (low : M.low w.tag) (r' : M.Pair l' w)
    (eq' : m=Face.sum M.s l'.face w.face y)
    (lo : -p.W<u) (hi : u<p.W) :
    M.trigger (n+u) i ↔ M.trigger (m+u) i :=
  Machine.trigger_eq (r.views eq low r' eq') lo hi

theorem band_lower (t : ∃ v, Carry.Close p.bottom.T n (p.tint v) (p.bottom.T/30))
    (lo : -p.Z≤n) : 100*p.Z<n := by
  obtain ⟨v,r⟩ := t
  obtain ⟨a,b⟩ := Gates.safe_band (p.central v) p.bottom.tp (room p) r
    (y:=n) (by have := p.bottom.xn;omega)
  by_cases nonneg : 0≤n
  · by_cases small : n<p.bottom.T
    · rw [Int.emod_eq_of_lt nonneg small] at a
      have := room p; have := p.bottom.tp;omega
    · have := room p; have := p.bottom.tp;omega
  · have := room p; have := p.bottom.tp
    rw [←Int.add_emod_right,Int.emod_eq_of_lt (by omega) (by omega)] at b
    omega

theorem trigger_lower (t : M.trigger n i) (lo : -p.Z≤n) : 100*p.Z<n := by
  have := p.bottom.tp
  exact band_lower ⟨_,t.1.mono (by omega)⟩ lo

theorem ordinary_lower (t : M.banOrd n) (lo : -p.Z≤n) : 100*p.Z<n := by
  have := p.bottom.tp
  obtain ⟨v,r⟩ := t.1
  exact band_lower ⟨v,r.mono (by omega)⟩ lo

end Machine
end
end GSH.CountClock
