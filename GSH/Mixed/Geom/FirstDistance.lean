module

public import GSH.Mixed.Geom.Availability

@[expose] public section

/-! The angular left arm, including a base-band one, has
ample room before its outer seam. -/
set_option autoImplicit false
namespace GSH.Scaled
open Stages Coarse Multiple FineSignal Physical
variable {σ τ r δ : Int} {m d n k f c : Nat} {L H A E I : Type}
    {U : Demand (n+4)} {S : Seed σ}
    {G : Clock S A E k U δ f c} {Y : Scale L H m r}

theorem Root.huge (R : Root σ k) (i : Nat) :
    10000*R.a.init<(R.a.lev (i+1)).T := by
  have := (R.a.step i).rho
  have := (R.a.positive i).1
  have := (R.a.step i).T
  have := (R.a.localBounds i).R
  have := Int.mul_pos R.a.tp (R.a.localBounds i).d
  omega

theorem Root.distant (R : Root σ k) {x g α : Int} {i h : Nat}
    (ok : Signed (R.width i) x)
    (gg : Signed R.Q g) (aa : Digit R.D α) :
    10000*R.a.init<R.cut i h x g α := by
  cases i with
  | zero => exact Int.lt_of_lt_of_le (R.huge h) (R.in_A h ok gg aa).1
  | succ j =>
    have := R.huge j
    have := (R.a.localBounds j).G
    have := R.a.initial_pos
    have := R.in_P_start j h ok gg aa
    omega

theorem Wiring.margin_left {W : Wiring G Y I d τ} {x : W.P.Arm}
    (h : W.P.left x) : 10000*W.frame.a<W.P.physical x := by
  obtain ⟨v,z,eq⟩ := Wiring.physical h
  rw [eq]
  exact G.B.R.distant z (Wiring.guarded h) (Wiring.alpha h)

end GSH.Scaled
namespace GSH.Pinning.Assembly

theorem firstDistance {E A : Type} {n k : Nat} {τ : Int} {P : Config E n τ}
    (B : Assembly P A k) {t : B.F.Tag} {x : Int} (l : B.F.L t x) :
    10000*P.pad<x := by
  obtain ⟨a,rfl,rfl,aa⟩ := l
  have e : 10000*B.F.a<B.W.P.physical a := Scaled.Wiring.margin_left aa.1.1
  have := B.lower_bound
  omega

end GSH.Pinning.Assembly
