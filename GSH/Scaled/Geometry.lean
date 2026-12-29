module

public import GSH.Scaled.Positions

@[expose] public section

/-!
Use n growth stages on the actual trial path. Three further
stages suffice for all the extra nominal positions. A stronger
joint exponent may be used to meet arbitrary preassigned phase
requirements.
-/
set_option autoImplicit false
namespace GSH.Scaled
open Ordinary High

variable {τ σ : Int} {k n i j h : Nat}

theorem weaken {a : Int} {p q : Tier} (g : Growth a σ k p q)
    (d : 0<q.d) (s : 0<σ) (u : τ∣σ) : Growth a τ k p q := by
  have le := Int.mul_le_mul_of_nonneg_right (Int.le_of_dvd s u) (Int.le_of_lt d)
  refine ⟨g.rho,g.d,g.R,?_,g.C,?_,g.W,g.L,g.B,g.M,g.link,g.order,?_⟩
  · have := g.T
    omega
  · have := g.G
    omega
  · intro v vp vb
    exact Int.dvd_trans (Int.mul_dvd_mul (Int.dvd_refl _) u) (g.phase _ vp vb)

namespace Root
variable (R : Root σ k)

theorem monotone (le : i≤j) : (R.a.lev i).M≤(R.a.lev j).M := by
  induction le with
  | refl => exact Int.le_refl _
  | @step l _ ih =>
    have a := R.a.initial_pos
    have b := R.a.localBounds l
    have := b.T
    have := b.W
    have := b.L
    have := b.M
    change _≤(R.a.lev (l+1)).M
    omega

theorem large (le : i≤j) : 1000*((R.a.lev i).M+(R.a.lev i).L+1)<R.a.total j := by
  have := R.monotone le
  have := Int.le_of_dvd (R.a.LP j) (R.a.through le)
  have := R.a.total_size j
  omega

theorem prefixDiv (le : i≤j) : (R.a.lev i).L∣R.a.total j :=
  Int.dvd_trans (R.a.through le) (R.a.total_div j)

noncomputable def frame (n : Nat) (tp : 0<τ) (u : τ∣σ) : Frame n τ k where
  a := R.a.init
  N := R.a.total (n+3)
  lev := R.a.lev
  ap := R.a.initial_pos
  tp := tp
  init := R.a.zero
  growth := fun i _ =>
    weaken (R.a.step i).toGrowth (R.a.localBounds i).d R.a.tp u
  large := R.large (by omega)
  div := R.prefixDiv (by omega)

variable {x g α : Int}

theorem proper (j : Nat) (h₁ : i≤j) (h₂ : h<j) (d : Signed (R.width i) x)
    (gg : Signed R.Q g) (aa : Digit R.D α) :
    0<R.cut i h x g α ∧ R.cut i h x g α<(R.a.lev j).M := by
  cases i with
  | zero =>
    obtain ⟨lo,hi⟩ := R.in_A h d gg aa
    have := (R.a.localBounds h).T'
    have := (R.a.localBounds h).W
    have := (R.a.localBounds h).L
    have := (R.a.localBounds h).M
    have := R.monotone (show h+1 ≤ j from h₂)
    omega
  | succ i =>
    have := R.in_P_start i h d gg aa
    have := R.in_P_end i h d gg aa
    have := R.a.initial_pos
    have := (R.a.localBounds i).T'
    have := (R.a.localBounds i).G
    have := (R.a.localBounds i).L
    have := (R.a.localBounds i).M
    have := R.monotone h₁
    omega

theorem short (j : Nat) (h₁ : i≤j) (h₂ : h<j) (d : Signed (R.width i) x)
    (gg : Signed R.Q g) (aa : Digit R.D α) :
    0<R.cut i h x g α ∧ 1000*R.cut i h x g α < R.a.total j := by
  have := R.proper j h₁ h₂ d gg aa
  have := R.a.total_size j
  have := R.a.LP j
  omega

theorem later (lo : j<i) (d : Signed (R.width i) x)
    (gg : Signed R.Q g) (aa : Digit R.D α) (h : Nat) :
    10000*((R.a.lev j).M+R.a.init)<R.cut i h x g α := by
  cases i with
  | zero => omega
  | succ i =>
    have := R.in_P_start i h d gg aa
    have := R.monotone (show j≤i by omega)
    have := R.a.initial_pos
    have := (R.a.step i).rho
    have := (R.a.step i).T
    have := (R.a.localBounds i).R
    have := (R.a.localBounds i).G
    have := Int.mul_pos R.a.tp (R.a.localBounds i).d
    have := (R.a.positive j).1
    omega

end Root
end GSH.Scaled

