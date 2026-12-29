module

public import GSH.Pack

@[expose] public section

/-!
Elementary block arithmetic for §2.8. A projected signed block is the
residue of the appropriate quotient. Restoring a different ordinary sum
in one block changes no lower residue and no higher quotient.
-/

set_option autoImplicit false
namespace GSH.Ordinary
open Pack
variable {q w N L u v v' z z' a a' b ε : Int}

def Enc (q w x v : Int) := x/q%w=v%w

theorem rem (p : 0<q) (z : Int) : Digit q (z%q) :=
  ⟨Int.emod_nonneg _ (Int.ne_of_gt p),Int.emod_lt_of_pos _ p⟩

theorem emod_decomp {i v : Int} (_p : 0<q) (e : i%q=v%q) :
    ∃ k, i=v+q*k := by
  obtain ⟨k,kp⟩ := Int.dvd_of_emod_eq_zero
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e)
  exact ⟨k,by omega⟩

theorem little (_p : 0<q) (h : Digit q a) : Enc q w a 0 := by
  unfold Enc
  rw [Int.ediv_eq_zero_of_lt h.1 h.2]

theorem padding (p : 0<q) (h : q*w ∣ a) : Enc q w a 0 :=
  (split p (show a%(q*w)=(0:Int)%(q*w) by rw [Int.emod_eq_zero_of_dvd h,Int.zero_emod])).2
    |>.trans (by simp)

theorem at_block (p : 0<q) (u : Int) (h : q*w ∣ b) : Enc q w (b+q*u) u := by
  unfold Enc
  rw [Int.add_mul_ediv_left _ _ (Int.ne_of_gt p),Int.add_emod]
  have z : b/q%w=0%w := padding p h
  rw [z,←Int.add_emod,Int.zero_add]

theorem combine (p : 0<q) (u : Digit q a) (v : Digit w b) :
    Digit (q*w) (a+q*b) := by
  obtain ⟨a0,al⟩ := u
  obtain ⟨b0,bl⟩ := v
  have l := Int.mul_nonneg (Int.le_of_lt p) b0
  have t := Int.mul_le_mul_of_nonneg_left (show b+1≤w by omega) (Int.le_of_lt p)
  rw [Int.mul_add,Int.mul_one] at t
  unfold Digit
  omega

theorem quot (p : 0<q) (r : 0<w) (z : Int) :
    z/(q*w)=(z/q)/w := by
  apply ((Int.ediv_emod_unique (a:=z) (r:=z%q+q*(z/q%w)) (Int.mul_pos p r)).mpr _).1
  refine ⟨?_,combine p (rem p _) (rem r _)⟩
  rw [Int.mul_assoc,Int.add_assoc,←Int.mul_add,Int.emod_add_mul_ediv,
    Int.emod_add_mul_ediv]

theorem upper {x y : Int} (p : 0<q) (l : 0<L) (div : q ∣ L) (same : x/q=y/q) :
    x/L=y/L := by
  obtain ⟨m,rfl⟩ := div
  have mpos : 0<m := by
    by_cases yes : 0<m
    · exact yes
    · have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt p) (show m≤0 by omega)
      omega
  rw [quot p mpos,quot p mpos,same]

theorem switch (p : 0<q) (r : 0<w) (h : z/q%w=v) (h' : Digit w v')
    (delta : z'=z+q*(v'-v)) :
    z'/q%w=v' ∧ z'/(q*w)=z/(q*w) ∧ z'%q=z%q := by
  have zq : z'/q=z/q+(v'-v) := by
    rw [delta,Int.add_mul_ediv_left _ _ (Int.ne_of_gt p)]
  have eq : v'+w*((z/q)/w)=z'/q := by
    have := Int.emod_add_mul_ediv (z/q) w
    omega
  have u := (Int.ediv_emod_unique r).mpr ⟨eq,h'⟩
  exact ⟨u.2,by rw [quot p r,quot p r,u.1],
    by rw [delta,Int.add_mul_emod_self_left]⟩

theorem stable (p : 0<q) (r : 0<w) (l : 0<L)
    (link : q*w ∣ L) (h : z/q%w=v) (h' : Digit w v') (delta : z'=z+q*(v'-v)) :
    z'/L=z/L :=
  upper (Int.mul_pos p r) l link (switch p r h h' delta).2.1

theorem range (l : 0<L) (same : z'/L=z/L) (g : Digit L z) : Digit L z' := by
  have e := Int.emod_add_mul_ediv z' L
  rw [same,Int.ediv_eq_zero_of_lt g.1 g.2,Int.mul_zero,Int.add_zero] at e
  exact e ▸ rem l z'

theorem right_cap (same : (a+b)/L=(a'+b)/L) :
    (a+b)%L-a=(a'+b)%L-a' := by
  have h := Int.emod_add_mul_ediv (a+b) L
  have f := Int.emod_add_mul_ediv (a'+b) L
  rw [same] at h
  omega

theorem carry_12 (p : 0<q) (l : -10≤ε) (u : ε≤10)
    (z a a' : Int) :
    -12≤(z%q+a%q-a'%q+ε)/q ∧ (z%q+a%q-a'%q+ε)/q≤12 := by
  obtain ⟨z₁,z₂⟩ := rem p z
  obtain ⟨a₁,a₂⟩ := rem p a
  obtain ⟨v₁,v₂⟩ := rem p a'
  rw [Int.le_ediv_iff_mul_le p,Int.ediv_le_iff_le_mul p]
  omega

theorem cross_block {u' : Int} (p : 0<q) (r : 0<w)
    (div : q*w ∣ N) (c : Enc q w a u) (c' : Enc q w a' u')
    (h : (a'+b)/q%w=u'+v) (l : -10≤ε) (e : ε≤10)
    (target : z=(a+b+ε)%N) : Close w 12 (u+v) (z/q) := by
  let src := a'+b
  let low := src%q + a%q - a'%q + ε
  let high := src/q + a/q - a'/q
  have ps := Int.emod_add_mul_ediv src q
  have pa := Int.emod_add_mul_ediv a q
  have pb := Int.emod_add_mul_ediv a' q
  have eq : a+b+ε=low+q*high := by
    unfold low high
    rw [Int.mul_sub,Int.mul_add]
    unfold src at *
    omega
  have near : z%(q*w)=(a+b+ε)%(q*w) := by
    rw [target,Int.emod_emod_of_dvd _ div]
  have mono := (split p near).2
  rw [eq,Int.add_mul_ediv_left _ _ (Int.ne_of_gt p)] at mono
  obtain ⟨t,tt⟩ := emod_decomp r c
  obtain ⟨m,mm⟩ := emod_decomp r c'
  have top : high=u+v+w*((src/q)/w+t-m) := by
    have s := Int.emod_add_mul_ediv (src/q) w
    change src/q%w=u'+v at h
    unfold high
    rw [Int.mul_sub,Int.mul_add]
    omega
  have bound := carry_12 p l e src a a'
  refine ⟨low/q,bound.1,bound.2,?_⟩
  rw [mono,top,←Int.add_assoc,Int.add_mul_emod_self_left,Int.add_comm]

end GSH.Ordinary
