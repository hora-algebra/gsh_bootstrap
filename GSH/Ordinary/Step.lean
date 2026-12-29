module

public import GSH.High.Layout
public import GSH.Ordinary.Packing

@[expose] public section

/-!
A tier can be completed at any given positive width of its reporting
block. The value d advertised to the certificate alphabet is determined
by earlier data alone.
-/

set_option autoImplicit false
namespace GSH.Ordinary
open High
variable {m n a τ w : Int} {k : Nat} {p q : Tier}

def big (m target : Int) := m*(max target 0+1)

theorem big_dvd (m target : Int) : m ∣ big m target := ⟨_,rfl⟩
theorem big_above (h : 0<m) (target : Int) : target < big m target := by
  have e := Int.mul_le_mul_of_nonneg_right (show 1≤m by omega)
    (show 0≤max target 0+1 by omega)
  rw [Int.one_mul] at e
  unfold big
  omega

def fact : Nat → Int
  | 0 => 1
  | n+1 => (n+1 : Int)*fact n

theorem fact_pos (n : Nat) : 0<fact n := by
  induction n with
  | zero => exact Int.zero_lt_one
  | succ n ih => exact Int.mul_pos (by omega) ih

theorem fact_div (n : Nat) (p : 0<m) (h : m≤n) : m ∣ fact n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [fact]
    by_cases e : m=(n:Int)+1
    · rw [e];exact Int.dvd_mul_right _ _
    · exact Int.dvd_trans (ih (by omega)) (Int.dvd_mul_left ..)

def rho (a : Int) (p : Tier) := 100*(p.M+a+10)+1
def period (a : Int) (p : Tier) := 1000*(rho a p+1)+1
def lower (q : Tier) := 2*q.T
def upperBlock (q : Tier) (w : Int) := lower q*w

structure Step (a τ : Int) (k : Nat) (p : Tier) (w : Int) (q : Tier) : Prop
    extends Growth a τ k p q where
  period_eq : q.d=period a p
  ramp : 100*q.G+2*upperBlock q w<q.W
  align : upperBlock q w ∣ q.W
  pad : upperBlock q w ∣ q.L

theorem complete (ap : 1≤a) (tp : 0<τ) (k : Nat) (mp : 0≤p.M) (lp : 0<p.L)
    (wp : 0<w) : ∃ q, Step a τ k p w q := by
  let d := period a p
  let r := rho a p
  let R := 100*((k^(20*d).toNat : Nat)*d+1000*d)+1
  let h := fact d.toNat*τ
  let T := big (p.L*h) (100*(R+τ*d+r+p.M+1))
  let C := T+2*(a+r+1)
  let G := 10000*(C+R+r+p.M+τ*d+1)+1
  let U := 2*T*w
  let W := big U (100*G+2*U)
  let L := big U (100*(W+10))
  let B := 1000*(W+L+G+R+1)+1
  let M := B+L+100*R
  let out : Tier := ⟨r,d,R,T,C,G,B,M,W,L⟩
  have pr : 0<r := by unfold r rho; omega
  have pd : 0<d := by unfold d period; omega
  have pR : 0<R := by
    have := Int.mul_nonneg (Int.natCast_nonneg (k^(20*d).toNat)) (Int.le_of_lt pd)
    unfold R
    omega
  have ht : 100*(R+τ*d+r+p.M+1)<T :=
    big_above (Int.mul_pos lp (Int.mul_pos (fact_pos _) tp)) _
  have pt : 0<T := by have := Int.mul_pos tp pd; omega
  have pu : 0<U := Int.mul_pos (by omega) wp
  have hw : 100*G+2*U<W := big_above pu _
  have dv : T ∣ U := Int.dvd_trans (Int.dvd_mul_left _ _) (Int.dvd_mul_right _ _)
  refine ⟨out,⟨⟨?_,?_,?_,ht,rfl,?_,?_,big_above pu _,?_,rfl,
    Int.dvd_trans (Int.dvd_mul_right ..) (big_dvd ..),
    Int.dvd_trans dv (big_dvd ..),?_⟩,rfl,hw,big_dvd ..,big_dvd ..⟩⟩
  · change 100*(p.M+a+10)<r
    unfold r rho;omega
  · change 1000*(rho a p+1)<period a p
    unfold period;omega
  · change 100*((k^(20*d).toNat : Nat)*d+1000*d)<R
    unfold R;omega
  · change 10000*(C+R+r+p.M+τ*d+1)<G
    unfold G;omega
  · change 100*G<W
    omega
  · change 1000*(W+L+G+R+1)<B
    unfold B;omega
  · intro u pos bound
    change u<d at bound
    have v : u*τ ∣ h := Int.mul_dvd_mul (fact_div _ pos (by omega)) (Int.dvd_refl _)
    exact Int.dvd_trans v (Int.dvd_trans (Int.dvd_mul_left ..) (big_dvd ..))

/- Total auxiliary function for arbitrary histories. It is used only
with the positive arguments of complete. -/
open Classical in
noncomputable def next (a τ : Int) (k : Nat) (p : Tier) (w : Int) :=
  if h : ∃ q, Step a τ k p w q then h.choose else p

theorem next_ok (ap : 1≤a) (tp : 0<τ) (k : Nat) (mp : 0≤p.M) (lp : 0<p.L)
    (wp : 0<w) : Step a τ k p w (next a τ k p w) := by
  unfold next
  split
  · next h => exact h.choose_spec
  · next h => exact False.elim (h (complete ap tp k mp lp wp))

structure Sizes (a : Int) (p q : Tier) : Prop where
  R : 0<q.R
  d : 0<q.d
  T : p.M+10*a<q.T
  T' : 0<q.T
  G : q.T+a<q.G
  W : q.T+a<q.W
  L : q.W<q.L
  L' : 0<q.L
  M : q.L<q.M

theorem sizes (ap : 1≤a) (tp : 0<τ) (mp : 0≤p.M) (g : Growth a τ k p q) :
    Sizes a p q := by
  have hr := g.rho
  have hd := g.d
  have pd : 0<q.d := by omega
  have dt := Int.mul_pos tp pd
  have rg := g.R
  have nr := Int.mul_nonneg (Int.natCast_nonneg (k^(20*q.d).toNat)) (Int.le_of_lt pd)
  have r : 0<q.R := by omega
  obtain ⟨_,_,_,t,f,j,v,u,b,m,_,_,_⟩ := g
  constructor <;> omega

end GSH.Ordinary
