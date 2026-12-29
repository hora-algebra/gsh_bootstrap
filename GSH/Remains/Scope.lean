module

public import GSH.Mixed.Geom.Plan

@[expose] public section

/-!
A comparison lemma for the genuine shortening rule of
Chapter 12.2. Only a truncated remainder, the two endpoint
trims and the specified bits of the top count are assumed.
-/
set_option autoImplicit false
namespace GSH.Fixture
open Mixed Mixed.Geom
variable {A : Type} {g : RawScale} {R : Raw A g} {K : Control R}
    {p q : Geom.Plan} {d e j m x y : Nat}

def attemptStage (K : Control R) (n : Nat) :=
  K.stage n≤2000 ∨ K.stage n+1=g.turns

structure Controls (K : Control R) (d : Nat) (p q : Geom.Plan) : Prop where
  a : p.Good K
  b : q.Good K
  left : p.i=q.i
  pitch : p.q=q.q
  end₁ : p.n-p.w=q.n-q.w
  end₂ : p.n-p.b=q.n-q.b
  near : p.near=q.near
  flags : K.kind p.n=K.kind q.n
  trim : K.trim p.n=K.trim q.n
  stage : attemptStage K p.n ↔ attemptStage K q.n
  large : 20*g.d+K.τ₀+1≤d
  after : d≤p.n
  later : d≤q.n
  narrow : ∀ u, u<d → (p.n%g.period=u ↔ q.n%g.period=u)

noncomputable def remain (K : Control R) (p : Geom.Plan) := p.n-p.del K

theorem retained (K : Control R) (p : Geom.Plan) (pos : 0<p.del K) :
    remain K p=p.n%g.period := by
  rcases p.del_cases K with h|⟨_,_,u⟩ <;> unfold remain <;> omega

theorem deleted (K : Control R) (p : Geom.Plan)
    (short : p.n%g.period<d) (wide : d≤p.n) :
    0<p.del K ↔ attemptStage K p.n ∧ p.i≤p.n%g.period := by
  have g₀ := K.scales.1
  have a : g.period≤p.n :=
    Nat.le_of_not_gt fun h => by rw [Nat.mod_eq_of_lt h] at short;omega
  have b := Nat.div_pos a g₀
  have c := Nat.mod_add_div p.n g.period
  rw [Nat.mul_comm] at c
  have t := Nat.mul_pos b g₀
  unfold Geom.Plan.del Control.attempt attemptStage
  split <;> omega

end GSH.Fixture

