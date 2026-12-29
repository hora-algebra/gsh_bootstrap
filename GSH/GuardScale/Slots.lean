module

public import GSH.GuardScale.Binding

@[expose] public section

/-!
The actual stride of the register equals the fine order times
the common phase modulus. Both physical sides supply a signed
decomposition. The whole inner summary is used only on the
left and only for basic coordinates.
-/
set_option autoImplicit false
namespace GSH.GuardScale
noncomputable section
open Classical GuardBook Pack Pinning
variable {A P R E L : Type} {w : Schema A P R} {n k : Nat} {τ : Int}
    {G : Config E n τ} {B : Assembly G L k}

namespace Binding
variable (H : Binding G w) (B : Assembly G L k)
    {x y z α β a b u v : Int} {t : B.T}


include H
theorem base : B.Q=G.Φ*(w.block B.first).size*3 := by
  change G.Φ*G.policy.order B.first*3=_
  rw [H.order]

theorem unit_lower : G.Φ*(w.block B.first).size∣B.W.P.A.W.N := by
  have a : B.Q∣B.W.P.A.W.q (Scaled.inner n) := B.W.P.A.div _
  have b : B.W.P.A.W.q (Scaled.inner n)∣B.W.P.A.W.N :=
    Int.dvd_trans (Int.dvd_mul_right ..) (B.W.P.A.W.divides (Scaled.inner n))
  exact Int.dvd_trans (by rw [H.base];exact Int.dvd_mul_right ..) (Int.dvd_trans a b)

def W : Window w B.first B.F.N where
  stride := G.D*G.Φ
  pos := Int.mul_pos G.pos G.fp
  divides := by
    rw [B.total,Int.mul_assoc]
    exact Int.mul_dvd_mul (Int.dvd_refl _) (H.unit_lower B)

theorem step : G.D≤(H.W B).stride :=
  (Int.mul_one G.D) ▸ (Int.mul_le_mul_of_nonneg_left
    (show 1≤G.Φ from G.fp) (Int.le_of_lt G.pos))

def Left (t : B.T) (g : Int) (l : Field B A P R) :=
  let f := H.key B t
  f.Left w.toScale l ∧
  (t.1=Scaled.inner n → Pins (H.memo B t) l) ∧
  (t.1≠Scaled.inner n → g=B.fixed t) ∧
  g=G.Φ*(H.W B).order+(B.pre t%G.Φ+G.Φ*(H.W B).block.enc l)

def Right (t : B.T) (h : Int) (r : Field B A P R) :=
  (H.key B t).Right w.toScale r ∧
  ∃ v i, Digit G.Φ (B.pre t%G.Φ+v) ∧
    h=v+G.Φ*(H.W B).block.enc r+G.Φ*(H.W B).order*(i-1)

theorem stripL (v : (B.guard t).L α) : ∃ l, H.Left B t α l := by
  obtain ⟨_,_,x,u,e⟩ := guardLeft (B.lowL v)
  obtain ⟨l,h,a,b⟩ := H.readL B u
  refine ⟨l,h,b,fun g => B.locked v g,?_⟩
  rw [e,H.order,a]

theorem stripR (v : (B.guard t).R β) : ∃ r, H.Right B t β r := by
  obtain ⟨y,u,i,v,d,_,e⟩ := guardRight (B.lowR v)
  obtain ⟨r,h,b⟩ := H.readR B v
  refine ⟨r,h,u,i,d,?_⟩
  rw [e,H.order,b]

end Binding
end
end GSH.GuardScale

