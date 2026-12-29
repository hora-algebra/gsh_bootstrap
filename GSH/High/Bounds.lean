module

public import GSH.High.Layout

@[expose] public section

/-! Linear consequences of the growth assumptions. -/
set_option autoImplicit false
namespace GSH.High

variable {n k i j : Nat} {τ x y a : Int} {p q : Tier}
structure General (a : Int) (p : Tier) : Prop where
  ap : 1≤a
  width : a≤p.W
  space : 100*(p.W+10)<p.L
  margin : 0≤p.R
  upper : 0≤p.M
  length : p.R≤p.M

structure Strong (a τ : Int) (p q : Tier) : Prop extends General a p where
  tp : 0<τ
  warm : q.d≤τ*q.d
  rho : 100*(p.M+a+10)<q.rho
  d : 1000*(q.rho+1)<q.d
  R : 100000*q.d<q.R
  T : 100*(q.R+τ*q.d+q.rho+p.M+1)<q.T
  C : q.C=q.T+2*(a+q.rho+1)
  G : 10000*(q.C+q.R+q.rho+p.M+τ*q.d+1)<q.G
  W : 100*q.G<q.W
  L : 100*(q.W+10)<q.L
  B : 1000*(q.W+q.L+q.G+q.R+1)<q.B
  M : q.M=q.B+q.L+100*q.R

theorem Growth.strong (g : Growth a τ k p q) (b : General a p) (tp : 0<τ) :
    Strong a τ p q := by
  have d : 0<q.d := by have := g.d;have := g.rho; have := b.ap; have := b.upper;omega
  have z := Int.mul_le_mul_of_nonneg_right (show 1≤τ by omega) (Int.le_of_lt d)
  have nn := Int.mul_nonneg (show (0:Int)≤(k^(20*q.d).toNat : Nat) by omega) (Int.le_of_lt d)
  exact ⟨b,tp,by omega,g.rho,g.d,by have := g.R;omega,g.T,g.C,g.G,g.W,g.L,g.B,g.M⟩

namespace Frame
variable (F : Frame n τ k)

theorem general (u : i≤n) : General F.a (F.lev i) := by
  induction i with
  | zero =>
    have := F.init
    have := F.ap
    constructor <;> omega
  | succ i ih =>
    have data := (F.growth i (by omega)).strong (ih (by omega)) F.tp
    rcases data with ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_⟩
    constructor <;> omega

theorem strong (u : i<n) : Strong F.a τ (F.lev i) (F.lev (i+1)) :=
  (F.growth i u).strong (F.general (by omega)) F.tp

theorem prior_width (u : i≤n) : (F.lev i).W≤(F.lev i).M+F.a := by
  cases i with
  | zero => have := F.init;omega
  | succ j =>
    change (F.lev (j+1)).W≤(F.lev (j+1)).M+F.a
    rcases F.strong (i:=j) (by omega) with ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_⟩
    omega

theorem grow (u : i≤j) (v : j≤n) :
    (F.lev i).W≤(F.lev j).W ∧ (F.lev i).M≤(F.lev j).M := by
  induction j with
  | zero =>
    have z : i=0 := by omega
    rw [z]
    omega
  | succ j ih =>
    by_cases eq : i=j+1
    · rw [eq];omega
    have p := ih (by omega) (by omega)
    have := F.prior_width (i:=j) (by omega)
    rcases F.strong (i:=j) (by omega) with ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_⟩
    change (F.lev i).W≤(F.lev (j+1)).W ∧ (F.lev i).M≤(F.lev (j+1)).M
    omega

theorem band_width {s : Family n} (b : F.band s x) :
    0≤x ∧ x<(F.lev (s.h.val+1)).W := by
  rcases F.strong s.h.isLt with ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_⟩
  unfold band at b
  dsimp only at b
  split at b <;> omega

theorem chain (u : i≤j) (v : j≤n) : (F.lev i).L ∣ (F.lev j).L := by
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero u];exact Int.dvd_refl _
  | succ j ih =>
    by_cases eq : i=j+1
    · rw [eq];exact Int.dvd_refl _
    have g := F.growth j (by omega)
    exact Int.dvd_trans (ih (by omega) (by omega)) (Int.dvd_trans g.link g.order)

theorem link (u : i≤j) (v : j<n) : (F.lev i).L ∣ (F.lev (j+1)).T :=
  Int.dvd_trans (F.chain u (by omega)) (F.growth j v).link

theorem modulus (u : i≤n) : (F.lev i).L ∣ F.N :=
  Int.dvd_trans (F.chain u (Nat.le_refl _)) F.div

end Frame
end GSH.High
