module

public import GSH.Mix.Residues

@[expose] public section

/-!
The order of phase choices in §§2.8, 4.7, 7.1 and 11.
All offsets and positions may be signed.
-/

set_option autoImplicit false
namespace GSH.Mix.Phases
open GSH.Mix.Residues

variable {b D T L m n q τ : Int}

/-- Choose the physical remainder before the lower signed guard
contribution. Once that contribution is set, a single request at the
bottom of the active module suffices. -/
theorem ordinary (pd : 0<D) (pb : 0<b) (turn : Coprime T b) (t : Int) :
    ∃ α, 0≤α ∧ α<D ∧ ∀ guard, ∃ s, 0≤s ∧ s<b ∧
      ∀ k, k%b=s → (D*(T*k+guard)+α)%b=t%b := by
  refine ⟨t%D,Int.emod_nonneg _ (Int.ne_of_gt pd),Int.emod_lt_of_pos _ pd,?_⟩
  intro g
  obtain ⟨v,h⟩ := turn.scale (t/D-g)
  refine ⟨v%b,Int.emod_nonneg _ (Int.ne_of_gt pb),Int.emod_lt_of_pos _ pb,?_⟩
  intro k hk
  have e := (congr_mul (m:=b) (x:=T) (y:=T) rfl hk).trans h
  have s : (T*k+g)%b=(t/D)%b := by
    rw [← show t/D-g+g=t/D by omega]
    apply congr_add e rfl
  apply continues (a:=t/D) _ s.symm
  rw [Int.mul_ediv_add_emod]

/-- The initial spare digit in the unshifted extra family.
Every guard and late contribution can vary freely by multiples of L. -/
theorem unshifted (pd : 0<D) (pl : 0<L) (turn : Coprime T L) (t : Int) :
    ∃ α v, 0≤α ∧ α<D ∧ 0≤v ∧ v<L ∧
      ∀ a, L ∣ a-T*v → (D*a+α)%L=t%L := by
  obtain ⟨α,lo,hi,choose⟩ := ordinary pd pl turn t
  obtain ⟨v,vlo,vhi,ok⟩ := choose 0
  refine ⟨α,v,lo,hi,vlo,vhi,?_⟩
  intro a h
  have k : a%L=(T*v+0)%L := by
    rw [Int.add_zero,Int.emod_eq_emod_iff_emod_sub_eq_zero]
    exact Int.emod_eq_zero_of_dvd h
  exact continues (ok v (Int.emod_eq_of_lt vlo vhi)) k.symm

/-- The active coarse shift is chosen before the angular tag. -/
theorem active_base {a b' b'' : Int}
    (p : 0<a) (m' : 0<b') (m'' : 0<b'')
    (turn : Coprime a (b'*b'')) (cop : Coprime b' b'')
    (width : a*(b'*b'')≤D) (p₀ r s : Int) :
    ∃ y, 0≤y ∧ a*y<D ∧ ∀ k, b'*b'' ∣ D →
      (p₀+D*k+a*y)%b'=r%b' ∧ (p₀+D*k+a*y)%b''=s%b'' := by
  obtain ⟨z,u,v⟩ := cop.crt (r-p₀) (s-p₀)
  obtain ⟨t,g⟩ := turn.scale z
  let b := b'*b''
  have pos : 0<b := Int.mul_pos m' m''
  let y := t%b
  have lo : 0≤y := Int.emod_nonneg _ (Int.ne_of_gt pos)
  have hi : y<b := Int.emod_lt_of_pos _ pos
  refine ⟨y,lo,Int.lt_of_lt_of_le (Int.mul_lt_mul_of_pos_left hi p) width,?_⟩
  intro k div
  have e : (a*y)%b=z%b :=
    (congr_mul (x:=a) (y:=a) rfl (Int.emod_emod t b)).trans g
  have zero := Int.emod_eq_zero_of_dvd (Int.dvd_trans div (Int.dvd_mul_right D k))
  have h : (p₀+D*k+a*y)%b=(p₀+z)%b := by
    apply congr_add _ e
    rw [Int.add_emod,zero,Int.add_zero,Int.emod_emod]
  have e1 := down h (Int.dvd_mul_right b' b'')
  have e2 := down h (Int.dvd_mul_left b' b'')
  have h1 : (p₀+z)%b'=r%b' := by
    rw [show r=p₀+(r-p₀) by omega]
    exact congr_add rfl u
  have h2 : (p₀+z)%b''=s%b'' := by
    rw [show s=p₀+(s-p₀) by omega]
    exact congr_add rfl v
  exact ⟨e1.trans h1,e2.trans h2⟩

/-- With real microscopic markers, a full combined window allows us
to require the absolute position condition itself before any lift.
The final lift then preserves that condition and gives any requested
exponent class. The distance conditions apply to the representative,
since the two markers are periodic throughout the pure interior. -/
theorem marked (pm : 0<m) (pn : 0<n) (cop : Coprime m n)
    (tau : Coprime m τ) (L a r : Int) (lift : Int → Int) :
    ∃ x k, L≤x ∧ x<L+m*n ∧ x%n=r%n ∧
      (x+q*k)%m=a%m ∧ k%τ=(lift x)%τ := by
  obtain ⟨u,h,g⟩ := cop.crt a r
  obtain ⟨x,lo,hi,s⟩ := in_band (Int.mul_pos pm pn) L u
  have hx := (down s (Int.dvd_mul_right m n)).trans h
  have gx := (down s (Int.dvd_mul_left m n)).trans g
  obtain ⟨k,keep,target⟩ := tau.crt 0 (lift x)
  refine ⟨x,k,lo,hi,gx,?_,target⟩
  have add := congr_mul (x:=q) (y:=q) rfl keep
  simpa using congr_add hx add

/-- When no microscopic markers occur, only a full period of phases
is needed, even for an absolute class with an independent exponent. -/
theorem quiet (pq : 0<q) (pm : 0<m) (tau : Coprime m τ)
    (L a : Int) (lift : Int → Int) :
    ∃ x k, L≤x ∧ x<L+q ∧ (x+q*k)%m=a%m ∧ k%τ=(lift x)%τ := by
  let d : Int := Int.gcd q m
  have good : 0<d := gcd_pos pq m
  obtain ⟨x,lo,hi,g⟩ := in_band good L a
  obtain ⟨u,ok⟩ := linear pq pm g
  have cap : d≤q := Int.le_of_dvd pq (Int.gcd_dvd_left q m)
  obtain ⟨k,keep,target⟩ := tau.crt u (lift x)
  refine ⟨x,k,lo,by omega,?_,target⟩
  rw [Int.add_comm]
  exact continues ok keep.symm

/-- A common position class modulo any multiple of both qτ and the
absolute modulus preserves the phase, exponent and congruence. -/
theorem lifts {A t x k c : Int} (abs : m∣A) (exp : q*τ∣A)
    (ok : (x+q*k)%m=t%m)
    (stay : c%A=(x+q*k)%A) :
    c%m=t%m ∧ ∃ j, c=x+q*j ∧ j%τ=k%τ := by
  obtain ⟨v,eq⟩ := difference (down stay exp)
  refine ⟨(down stay abs).trans ok,k+v*τ,?_,?_⟩
  · grind
  · rw [Int.add_mul_emod_self_right]

/-- Compensating the early guard and all lower contributions changes
the request, and never constrains which of the permitted upper values
realizes that request. -/
theorem offset (pn : 0<n) (cop : Coprime m n) (t : Int) :
    ∀ lower, ∃ r, 0≤r ∧ r<n ∧ ∀ upper, upper%n=r →
      (lower+m*upper)%n=t%n := by
  intro lower
  obtain ⟨u,h⟩ := cop.scale (t-lower)
  refine ⟨u%n,Int.emod_nonneg _ (Int.ne_of_gt pn),Int.emod_lt_of_pos _ pn,?_⟩
  intro v hv
  have g := (congr_mul (x:=m) (y:=m) rfl hv).trans h
  rw [show t=lower+(t-lower) by omega]
  exact congr_add rfl g

end GSH.Mix.Phases
