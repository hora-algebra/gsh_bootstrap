module

public import GSH.Mix.KeyCert
public import GSH.Mix.Omissions

@[expose] public section

/-!
Products split at positions of an equal lifted phase in a pure
word. A finite overlap of q times the factorial suffices on each
side. The proof uses no cancellation and no group hypothesis.
-/

set_option autoImplicit false
namespace GSH.Mix.Products
open GSH.Mix.Period GSH.Mix.Runs GSH.Mix.Residues GSH.Mix.Phases

variable {A M : Type} {n : Nat} {p q x y a b c u v l r s τ : Int}
  {f h : Int → A} {g : Int → M}

theorem pigeon (small : Small (fun _ : M => True) n) (word : Int → M) :
    ∃ i j : Int, 0≤i ∧ i<j ∧ j≤n ∧ word i=word j := by
  by_cases yes : ∃ i j : Int, 0≤i ∧ i<j ∧ j≤n ∧ word i=word j
  · exact yes
  have nodup : ((List.range (n+1)).map (fun i : Nat => word i)).Nodup := by
    apply List.nodup_iff_pairwise_ne.mpr
    apply List.pairwise_map.mpr
    apply List.nodup_iff_pairwise_ne.mp List.nodup_range |>.imp_of_mem
    intro i j hi hj ne eq
    have := List.mem_range.mp hi
    have := List.mem_range.mp hj
    by_cases lt : i<j
    · exact yes ⟨i,j,by omega,by omega,by omega,eq⟩
    exact yes ⟨j,i,by omega,by omega,by omega,eq.symm⟩
  have bound := small.test nodup (fun _ _ => trivial)
  simp at bound
  omega

theorem recurrence (small : Small (fun _ : M => True) n)
    (step : ∀ i j, 0≤i → i<r → 0≤j → j<r → g i=g j → g (i+1)=g (j+1))
    (lo : product n≤x) (hi : y≤r) (xy : x≤y)
    (phase : x%product n=y%product n) : g x=g y := by
  obtain ⟨i,j,ge,lt,cap,eq⟩ := pigeon small g
  have base := prod_bound n
  have unit : ∀ z, (n:Int)≤z → z+(j-i)≤r → g z=g (z+(j-i)) := by
    intro z first last
    apply walk (P:=fun t => g t=g (t+(j-i))) (l:=i)
      (by rwa [show i+(j-i)=j by omega]) (by omega)
    intro t a b same
    rw [show t+1+(j-i)=t+(j-i)+1 by omega]
    exact step _ _ (by omega) (by omega) (by omega) (by omega) same
  obtain ⟨k,ke⟩ := difference (down phase.symm (prod_dvd (by omega : 0<j-i) (by omega)))
  have pk : 0≤k := by
    apply Int.le_of_mul_le_mul_right (a:=j-i) (b:=0) (c:=k) _ (by omega)
    rw [Int.zero_mul]; omega
  suffices h : ∀ m : Nat, m≤k → g x=g (x+(m:Int)*(j-i)) by
    simpa [Int.toNat_of_nonneg pk,←ke] using h k.toNat (by omega)
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro le
    rw [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul,←Int.add_assoc]
    have a := Int.mul_le_mul_of_nonneg_right le (show 0≤j-i by omega)
    rw [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul] at a
    have := Int.mul_nonneg (show (0:Int)≤m by omega) (show 0≤j-i by omega)
    exact (ih (by omega)).trans (unit _ (by omega) (by omega))

/-- A product on each interval, with the two facts used below made
explicit. This includes monoid morphisms and deterministic transitions
on decorated strings. -/
structure Map (f : Int → A) (M : Type) where
  val : Int → Int → M
  mul : M → M → M
  cat : ∀ x y z, x≤y → y≤z → val x z=mul (val x y) (val y z)
  congr : ∀ x y k, 0≤k → Keys.MatchAt f f x y k → val x (x+k)=val y (y+k)

theorem same_phase (per : Periodic q h) (word : Same l r f h)
    (phase : x%q=y%q) (lo : l≤x ∧ l≤y) (hi : x+s≤r ∧ y+s≤r) :
    Keys.MatchAt f f x y s := by
  intro i a b
  rw [word (x+i) (by omega) (by omega),word (y+i) (by omega) (by omega)]
  exact per.value (congr_add phase rfl)

variable (m : Map f M)
include m

theorem same_product (per : Periodic q h) (word : Same l r f h)
    (phase : x%q=y%q) (lo : l≤x ∧ l≤y) (hi : x+s≤r ∧ y+s≤r) (pos : 0≤s) :
    m.val x (x+s)=m.val y (y+s) :=
  m.congr x y s pos (same_phase per word phase lo hi)

theorem repeat_left (small : Small (fun _ : M => True) n)
    (pq : 0<q) (per : Periodic q h) (word : Same l r f h)
    (low : l≤a) (high : a+y*q≤r) (early : c≤a)
    (warm : product n≤x) (xy : x≤y)
    (phase : x%product n=y%product n) :
    m.val c (a+x*q)=m.val c (a+y*q) := by
  apply recurrence (g:=fun i => m.val c (a+i*q)) (r:=y) small _ warm
    (Int.le_refl _) xy phase
  intro i j li hi lj hj eq
  have lo1 := Int.mul_nonneg li (Int.le_of_lt pq)
  have lo2 := Int.mul_nonneg lj (Int.le_of_lt pq)
  have hi1 := Int.mul_le_mul_of_nonneg_right (show i+1≤y by omega) (Int.le_of_lt pq)
  have hi2 := Int.mul_le_mul_of_nonneg_right (show j+1≤y by omega) (Int.le_of_lt pq)
  rw [Int.add_mul,Int.one_mul] at hi1 hi2
  try dsimp at eq ⊢
  rw [Int.add_mul,Int.one_mul,Int.add_mul,Int.one_mul,
      ←Int.add_assoc,←Int.add_assoc,
      m.cat c (a+i*q) _ (by omega) (by omega),m.cat c (a+j*q) (a+j*q+q)
        (by omega) (by omega),eq]
  rw [same_product m per word (x:=a+i*q) (y:=a+j*q)
      (by rw [Int.add_mul_emod_self_right,Int.add_mul_emod_self_right])
      (by omega) (by omega) (Int.le_of_lt pq)]

theorem repeat_right (small : Small (fun _ : M => True) n)
    (pq : 0<q) (per : Periodic q h) (word : Same l r f h)
    (low : l≤a-y*q) (high : a≤r) (later : a≤c)
    (warm : product n≤x) (xy : x≤y)
    (phase : x%product n=y%product n) :
    m.val (a-x*q) c=m.val (a-y*q) c := by
  apply recurrence (g:=fun i => m.val (a-i*q) c) (r:=y) small _ warm
    (Int.le_refl _) xy phase
  intro i j li hi lj hj eq
  have lo1 := Int.mul_nonneg li (Int.le_of_lt pq)
  have lo2 := Int.mul_nonneg lj (Int.le_of_lt pq)
  have hi1 := Int.mul_le_mul_of_nonneg_right (show i+1≤y by omega) (Int.le_of_lt pq)
  have hi2 := Int.mul_le_mul_of_nonneg_right (show j+1≤y by omega) (Int.le_of_lt pq)
  rw [Int.add_mul,Int.one_mul] at hi1 hi2
  try dsimp at eq ⊢
  rw [Int.add_mul,Int.one_mul,Int.add_mul,Int.one_mul,
      m.cat (a-(i*q+q)) (a-i*q) _ (by omega) (by omega),
      m.cat (a-(j*q+q)) (a-j*q) _ (by omega) (by omega),eq]
  have same := same_product m per word (x:=a-(i*q+q)) (y:=a-(j*q+q))
    (by rw [←show (i+1)*q=i*q+q by grind,←show (j+1)*q=j*q+q by grind,
        Int.sub_mul_emod_self_right,Int.sub_mul_emod_self_right])
    (by omega) (by omega) (Int.le_of_lt pq)
  rw [show a-(i*q+q)+q=a-i*q by omega,show a-(j*q+q)+q=a-j*q by omega] at same
  rw [same]



/-- One lifted phase makes both partial products stable. The
cut-point distance may be arbitrarily large relative to the
factorial or period. -/
theorem split (small : Small (fun _ : M => True) n)
    (pq : 0<q) (per : Periodic q h) (word : Same l r f h)
    (phase : x%(q*product n)=y%(q*product n)) (xy : x≤y)
    (left : l≤x-product n*q) (right : y+product n*q≤r)
    (early : u≤x-product n*q) (later : y+product n*q≤v) :
    m.val u x=m.val u y ∧ m.val x v=m.val y v := by
  obtain ⟨i,delta⟩ := difference phase.symm
  have pos := prod_pos n
  have ipos : 0≤i := by
    have := Int.mul_pos pq pos
    apply Int.le_of_mul_le_mul_right
      (show 0*(q*product n)≤i*(q*product n) by rw [Int.zero_mul]; omega) this
  let a := product n
  let b := a+i*product n
  have grow := Int.mul_nonneg ipos (Int.le_of_lt pos)
  have ab : a≤b := by unfold b;omega
  have use : a%product n=b%product n := by rw [show b=a+i*product n by rfl,Int.add_mul_emod_self_right]
  have diff : x-product n*q+b*q=y := by unfold b a;grind
  have back : y+product n*q-b*q=x := by unfold b a;grind
  have lhs := repeat_left m (a:=x-product n*q) small pq per word left (by
      rw [diff];have := Int.mul_pos pos pq;omega)
      early (Int.le_refl (product n)) ab use
  have rhs := repeat_right m (a:=y+product n*q) small pq per word (by
      rw [back];have := Int.mul_pos pos pq;omega)
      right later (Int.le_refl (product n)) ab use
  rw [Int.sub_add_cancel,diff] at lhs
  rw [Int.add_sub_cancel,back] at rhs
  exact ⟨lhs,rhs.symm⟩

end GSH.Mix.Products
