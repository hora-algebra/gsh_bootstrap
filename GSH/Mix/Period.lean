module

public import GSH.Mix.Residues

@[expose] public section

/-!
Two-sided periodic strings. An elementary orbit argument proves
Fine–Wilf with its sharp threshold, and a Bézout identity gives the
matching lower bound on the common multiples.
-/

set_option autoImplicit false
namespace GSH.Mix.Period
open GSH.Mix.Residues

variable {A : Type} {f g : Int → A} {u v p t w x y l r : Int}

def Periodic (p : Int) (f : Int → A) := ∀ x, f (x+p)=f x
def Same (l r : Int) (f g : Int → A) := ∀ i, l≤i → i<r → f i=g i

theorem Periodic.natural (h : Periodic u f) (x : Int) (n : Nat) :
    f (x+n*u)=f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show x+(n.succ:Int)*u=(x+n*u)+u by push_cast;grind]
    exact (h _).trans ih

theorem Periodic.all (h : Periodic u f) (x n : Int) : f (x+n*u)=f x := by
  by_cases pos : 0≤n
  · simpa [Int.toNat_of_nonneg pos] using h.natural x n.toNat
  have a := h.natural (x+n*u) (-n).toNat
  rw [Int.toNat_of_nonneg (show 0≤ -n by omega),Int.neg_mul,
      show x+n*u+ -(n*u)=x by omega] at a
  exact a.symm

theorem Periodic.value (h : Periodic u f) (eq : x%u=y%u) : f x=f y := by
  obtain ⟨k,e⟩ := difference eq
  rw [e,h.all]

theorem Periodic.reduce (h : Periodic u f) (x : Int) : f (x%u)=f x :=
  h.value (Int.emod_emod x u)

theorem Periodic.more (h : Periodic u f) (div : u∣v) : Periodic v f := by
  obtain ⟨k,e⟩ := div
  intro x
  rw [e,Int.mul_comm u k,h.all]

theorem Periodic.translate (h : Periodic u f) (l : Int) :
    Periodic u (fun x => f (l+x)) := by
  intro x
  dsimp
  rw [←Int.add_assoc,h]

theorem one (p : 0<u) (a : Periodic u f) (b : Periodic u g)
    (eq : Same 0 u f g) : f=g := by
  funext x
  rw [← a.reduce x, ← b.reduce x]
  exact eq _ (Int.emod_nonneg _ (Int.ne_of_gt p)) (Int.emod_lt_of_pos _ p)

theorem one_at (p : 0<u) (a : Periodic u f) (b : Periodic u g)
    (span : l+u≤r) (eq : Same l r f g) : f=g := by
  have shifted := one p (a.translate l) (b.translate l)
    (fun i lo hi => eq (l+i) (by omega) (by omega))
  funext x
  have same := congrFun shifted (x-l)
  simpa [show l+(x-l)=x by omega] using same

theorem band_unique (exact : x%p=y%p) (narrow : x<y+p ∧ y<x+p) : x=y := by
  obtain ⟨k,e⟩ := difference exact
  have pp : 0≤p := by omega
  by_cases neg : k<0
  · have := Int.mul_le_mul_of_nonneg_right (show k≤ -1 by omega) pp
    omega
  by_cases pos : 0<k
  · have := Int.mul_le_mul_of_nonneg_right (show 1≤k by omega) pp
    omega
  rw [show k=0 by omega,Int.zero_mul] at e
  omega

/-- At most one residue of an orbit falls into the omitted final p
positions of the u-period. If the edge there changed the symbol,
walking forward could never return to its starting symbol. -/
theorem last_edges (pu : 0<u) (su : p∣u) (sv : p∣v)
    (a : Periodic u f) (early : ∀ i, 0≤i → i<u-p → f (i+v)=f i)
    (end₀ : u-p≤x) (end₁ : x<u) : f (x+v)=f x := by
  by_cases yes : f (x+v)=f x
  · exact yes
  have step : ∀ i, i%p=x%p → f i≠f x → f (i+v)=f i := by
    intro i same wrong
    let z := i%u
    have lo : 0≤z := Int.emod_nonneg _ (Int.ne_of_gt pu)
    have hi : z<u := Int.emod_lt_of_pos _ pu
    have low : z<u-p := by
      by_cases first : z<u-p
      · exact first
      have eq : z%p=x%p := (Int.emod_emod_of_dvd i su).trans same
      have sameZ : z=x := band_unique eq (by omega)
      have g := a.reduce i
      exact False.elim (wrong (g.symm.trans (congrArg f sameZ)))
    have h : f (i+v)=f (z+v) := a.value (congr_add (Int.emod_emod i u).symm rfl)
    exact h.trans ((early z lo low).trans (a.reduce i))
  have active : ∀ n : Nat, 0<n → f (x+n*v)=f (x+v) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro _
      by_cases init : n=0
      · subst n; simp
      have val := ih (by omega)
      have diff : f (x+n*v)≠f x := fun r => yes (val.symm.trans r)
      have cyc : (x+n*v)%p=x%p :=
        down (Int.add_mul_emod_self_right x n v) sv
      rw [show x+(n.succ:Int)*v=x+n*v+v by push_cast;grind]
      exact (step _ cyc diff).trans val
  have stop := active u.toNat (by omega)
  rw [Int.toNat_of_nonneg (Int.le_of_lt pu),Int.mul_comm u v,a.all] at stop
  exact False.elim (yes stop.symm)

theorem overlap (pu : 0<u) (pv : 0<v) (su : p∣u) (sv : p∣v)
    (a : Periodic u f) (b : Periodic v g)
    (eq : Same 0 (u+v-p) f g) : f=g := by
  have cap := Int.le_of_dvd pu su
  have early : ∀ i, 0≤i → i<u-p → f (i+v)=f i := by
    intro i lo hi
    rw [eq (i+v) (by omega) (by omega),b,eq i lo (by omega)]
  have more : Periodic v f := by
    intro i
    let j := i%u
    have lo : 0≤j := Int.emod_nonneg _ (Int.ne_of_gt pu)
    have hi : j<u := Int.emod_lt_of_pos _ pu
    have h : f (i+v)=f (j+v) := a.value (congr_add (Int.emod_emod i u).symm rfl)
    have next : f (j+v)=f j := by
      by_cases e : j<u-p
      · exact early _ lo e
      · exact last_edges pu su sv a early (by omega) hi
    exact h.trans (next.trans (a.reduce i))
  exact one pv more b (fun i lo hi => eq _ lo (by omega))

theorem fine_wilf (pu : 0<u) (pv : 0<v)
    (a : Periodic u f) (b : Periodic v g)
    (span : l+u+v-(Int.gcd u v : Int)≤r) (eq : Same l r f g) : f=g := by
  have shifted := overlap pu pv (Int.gcd_dvd_left u v) (Int.gcd_dvd_right u v)
    (a.translate l) (b.translate l) (fun i lo hi => eq (l+i) (by omega) (by omega))
  funext x
  have same := congrFun shifted (x-l)
  simpa [show l+(x-l)=x by omega] using same

/-- Any common positive multiple already spans a Fine–Wilf interval. -/
theorem gap (pu : 0<u) (pv : 0<v) (pw : 0<w) (a : u∣w) (b : v∣w) :
    u+v-(Int.gcd u v : Int) ≤ w := by
  let s : Int := Int.gcd u v
  have ps : 0<s := gcd_pos pu _
  have su : s≤u := Int.le_of_dvd pu (Int.gcd_dvd_left u v)
  have sv : s≤v := Int.le_of_dvd pv (Int.gcd_dvd_right u v)
  obtain ⟨x,h⟩ := a
  obtain ⟨y,f⟩ := b
  obtain ⟨c,d,e⟩ := bezout (Int.le_of_lt pu) (Int.le_of_lt pv)
  change s=c*u+d*v at e
  have first : s*(u+v-s)≤u*v := by
    have z := Int.mul_nonneg (show 0≤u-s by omega) (show 0≤v-s by omega)
    grind
  have div : u*v ∣ s*w := ⟨c*y+d*x,by grind⟩
  exact Int.le_of_mul_le_mul_left
    (Int.le_trans first (Int.le_of_dvd (Int.mul_pos ps pw) div)) ps

theorem two_alignments (pu : 0<u) (pv : 0<v)
    (a : Periodic u f) (b : Periodic v g) (eq : Same l r f g)
    (x₀ : l≤x) (xy : x<y) (y₁ : y≤r)
    (left : x%u=y%u) (right : x%v=y%v) :
    f=g := by
  have lu : u ∣ y-x := by
    obtain ⟨k,h⟩ := difference left.symm
    exact ⟨k,by rw [Int.mul_comm]; omega⟩
  have rv : v ∣ y-x := by
    obtain ⟨k,h⟩ := difference right.symm
    exact ⟨k,by rw [Int.mul_comm]; omega⟩
  have width := gap pu pv (show 0<y-x by omega) lu rv
  exact fine_wilf pu pv a b (by omega) eq

def Least (u : Int) (f : Int → A) :=
  0<u ∧ Periodic u f ∧ ∀ t, 0<t → Periodic t f → u≤t

theorem Least.unique {a : Least u f} {b : Least v g} (eq : f=g) :
    u=v := by
  subst g
  exact Int.le_antisymm (a.2.2 _ b.1 b.2.1) (b.2.2 _ a.1 a.2.1)

theorem Least.divides (a : Least u f) (b : Periodic v f) : u∣v := by
  have pu := a.1
  have r : Periodic (v%u) f := by
    intro x
    rw [a.2.1.value (y:=x+v) (congr_add rfl (Int.emod_emod _ _)),b]
  have lo := Int.emod_nonneg v (Int.ne_of_gt pu)
  have hi := Int.emod_lt_of_pos v pu
  have zero : v%u=0 := by
    by_cases p : 0<v%u
    · have := a.2.2 _ p r
      omega
    omega
  exact Int.dvd_of_emod_eq_zero zero

end GSH.Mix.Period
