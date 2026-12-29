module

public import GSH.Mix.Carry
public import GSH.Mix.Phases

@[expose] public section

/-!
Exact omission test, simultaneous reporting witness and integer bottom
phase. The ordinary tuple can have many nonfixed coordinates. One of these
alone is sufficient to witness every missing truncation that cannot be
certified on the other coordinates.
-/

set_option autoImplicit false
namespace GSH.Mix.Carry

variable {C : Clock} {i j m : Nat} {d : Nat → Int}

/-- The forbidden word at the truncation after digit j, under the room
assumption below. Indices strictly above j are irrelevant. -/
def forbidden (c : Clock) (j i : Nat) : Int :=
  if i=0 then c.b 0 - 1 - c.lost j else c.b i - 1

theorem Clock.omitted (c : Clock) (skip : c.skip j = 1)
    (room : c.lost j < c.b 0) :
    Canonical c (forbidden c j) j ∧
    val c (forbidden c j) j = c.w j - 1 ∧
    forbidden c j j = c.b j - 1 := by
  have pos : 0 < j := by
    by_cases zero : j = 0
    · rw [zero,c.init] at skip
      omega
    omega
  obtain ⟨f,canon,eq⟩ := c.decode (m:=j)
    (show 0 ≤ c.w j - 1 by have := c.pos j; omega) (by omega)
  obtain ⟨lo,hi⟩ := canon.digits.high pos (by omega)
  have same : ∀ i, i<j → forbidden c j i=f i := by
    intro i lt
    by_cases z : i=0
    · rw [z,forbidden,ite_eq_left rfl]; omega
    rw [forbidden,ite_eq_right z,hi i (by omega) lt]
  refine ⟨⟨?_,?_⟩,(val_eq same).trans eq,?_⟩
  · intro i lt
    rw [same i lt]
    exact canon.digits i lt
  · intro k hk
    rw [val_eq (d:=forbidden c j) (f:=f) (fun i h => same i (by omega))]
    exact canon.range k hk
  rw [forbidden,ite_eq_right (by omega)]

def Pass (c : Clock) (d : Nat → Int) (m : Nat) (visible : Nat → Prop) :=
  ∀ j, j < m → c.skip j = 1 →
    ∃ i, i ≤ j ∧ visible i ∧ d i ≠ forbidden c j i

theorem Pass.canonical {visible : Nat → Prop} (ok : Pass C d m visible)
    (ord : Ordinary C d m) (room : C.lost m < C.b 0) : Canonical C d m := by
  induction m with
  | zero =>
    refine ⟨ord,?_⟩
    intro i e
    rw [show i=0 by omega,val,C.start]
    decide
  | succ j ih =>
    have small : C.lost j < C.b 0 := Int.lt_of_le_of_lt (C.full j) room
    have prev := ih (fun i lt => ok i (by omega)) (ord.lower (Nat.le_succ _)) small
    obtain ⟨lo,hi⟩ := ord j (Nat.lt_succ_self j)
    apply (prev.extend lo hi).mpr
    rintro ⟨sk,top,max⟩
    obtain ⟨i,le,_,ne⟩ := ok j (Nat.lt_succ_self j) sk
    obtain ⟨canon,e,b⟩ := C.omitted sk small
    by_cases eq : i=j
    · exact ne (eq.symm ▸ max.trans b.symm)
    exact ne (prev.unique canon (top.trans e.symm) i (by omega))

theorem Canonical.all_pass (canon : Canonical C d m) (room : C.lost m < C.b 0) :
    Pass C d m (fun _ => True) := by
  intro j lt sk
  obtain ⟨_,e,b⟩ := C.omitted sk (Int.lt_of_le_of_lt (C.more (Nat.le_of_lt lt)) room)
  obtain ⟨lo,hi⟩ := canon.digits j lt
  have prev := canon.down (Nat.le_of_lt lt)
  have no := (prev.extend lo hi).mp (canon.down lt)
  by_cases found : ∃ i, i≤j ∧ d i ≠ forbidden C j i
  · obtain ⟨i,le,ne⟩ := found
    exact ⟨i,le,trivial,ne⟩
  have all : ∀ i, i≤j → d i = forbidden C j i := by
    intro i le
    by_cases eq : d i = forbidden C j i
    · exact eq
    exact False.elim (found ⟨i,le,eq⟩)
  exact False.elim (no ⟨sk,(val_eq (fun i h => all i (Nat.le_of_lt h))).trans e,
                           (all j (Nat.le_refl _)).trans b⟩)

theorem least_if (P : Nat → Prop) (n : Nat) :
    ∃ k, k ≤ n ∧ (k < n → P k) ∧ (∀ i, i<n → P i → k≤i) := by
  induction n with
  | zero => exact ⟨0,by omega,by omega,by omega⟩
  | succ n ih =>
    obtain ⟨k,le,ok,first⟩ := ih
    by_cases lt : k < n
    · refine ⟨k,by omega,fun _ => ok lt,?_⟩
      intro i h p
      by_cases stop : i=n
      · omega
      exact first i (by omega) p
    by_cases p : P n
    · refine ⟨n,by omega,fun _ => p,?_⟩
      intro i h good
      by_cases stop : i=n
      · omega
      have := first i (by omega) good
      omega
    refine ⟨n+1,by omega,by omega,?_⟩
    intro i h good
    by_cases stop : i=n
    · exact False.elim (p (stop ▸ good))
    have := first i (by omega) good
    omega

/-- At most one active digit needs to be requested with fixed left
summand. The exceptional first digit must be otherwise visible. -/
theorem Canonical.one_request (canon : Canonical C d m) (room : C.lost m < C.b 0)
    (visible : Nat → Prop) (bottom : visible 0) :
    ∃ k, k≤m ∧ (k<m → ¬visible k ∧ d k ≠ C.b k-1) ∧
      Pass C d m (fun i => visible i ∨ i=k) := by
  obtain ⟨k,le,request,first⟩ :=
    least_if (fun i => ¬visible i ∧ d i ≠ C.b i-1) m
  refine ⟨k,le,request,?_⟩
  intro j lt sk
  obtain ⟨i,ij,_,diff⟩ := canon.all_pass room j lt sk
  by_cases seen : visible i
  · exact ⟨i,ij,Or.inl seen,diff⟩
  have nz : i ≠ 0 := fun h => seen (h.symm ▸ bottom)
  rw [forbidden,ite_eq_right nz] at diff
  have ki := first i (by omega) ⟨seen,diff⟩
  obtain ⟨hidden,ne⟩ := request (by omega)
  have nz' : k ≠ 0 := fun h => hidden (h.symm ▸ bottom)
  refine ⟨k,by omega,Or.inr rfl,?_⟩
  rw [forbidden,ite_eq_right nz']
  exact ne

/-- Any digit with a rectangular range of valid decompositions has
the claimed two-sided maximum test. A guard can be exposed without a
digit name by assigning one side to find a nonmaximal summand. -/
theorem maximum_test {U V : Int → Prop} {x y b : Int}
    (max : ∃ u v, U u ∧ V v ∧ u+v=b-1)
    (ord : ∀ a c, U a → V c → a+c < b) (ux : U x) (vy : V y) :
    x+y=b-1 ↔ (∀ a, U a → a≤x) ∧ (∀ c, V c → c≤y) := by
  constructor
  · intro eq
    constructor
    · intro a u; have := ord a y u vy; omega
    · intro c v; have := ord x c ux v; omega
  · rintro ⟨left,right⟩
    obtain ⟨a,c,u,v,eq⟩ := max
    have := left a u
    have := right c v
    have := ord x y ux vy
    omega

end GSH.Mix.Carry

namespace GSH.Mix.Phases
open GSH.Mix.Residues

def product : Nat → Int
  | 0 => 1
  | n+1 => (n+1:Int)*product n

theorem prod_pos (x : Nat) : 0 < product x := by
  induction x with
  | zero => decide
  | succ x ih => rw [product]; exact Int.mul_pos (by omega) ih

theorem prod_dvd {b : Int} {x : Nat} (p : 0<b) (small : b≤x) : b∣product x := by
  induction x with
  | zero => omega
  | succ x ih =>
    rw [product]
    by_cases mid : b≤x
    · exact Int.dvd_trans (ih mid) (Int.dvd_mul_left _ _)
    · exact show b ∣ _ from ⟨_,congrArg (fun v => v*product x) (show (x:Int)+1=b by omega)⟩

theorem prod_bound (x : Nat) : (x:Int)≤product x := by
  cases x with
  | zero => decide
  | succ x =>
    have := Int.mul_le_mul_of_nonneg_left (show 1≤product x by have := prod_pos x;omega)
      (show (0:Int)≤x+1 by omega)
    rw [Int.mul_one] at this
    rw [product]
    omega

/-- The unused bottom phase digit of §2.7 and its signed complement.
For any desired phase modulo b, every higher left contribution works.
The requested phase itself can depend on all earlier guard data. -/
theorem phase {x : Nat} {b : Int} (p : 0<b) (small : b≤x) (v : Int) :
    ∃ σ : Int, 0≤σ ∧ σ<x ∧ σ<2*product x ∧
       (∀ u, (σ+2*product x*u)%b = v%b) ∧
       (∀ t, 0≤t → t<2*product x →
         -(2*product x)<t-σ ∧ t-σ<2*product x ∧ σ+(t-σ)=t) := by
  have lo := Int.emod_nonneg v (Int.ne_of_gt p)
  have hi := Int.emod_lt_of_pos v p
  have := prod_bound x
  refine ⟨v%b,lo,by omega,by omega,?_,by omega⟩
  intro u
  have d := Int.dvd_trans (prod_dvd p small) (Int.dvd_mul_left 2 _)
  have dv := Int.dvd_trans d (Int.dvd_mul_right _ u)
  rw [Int.add_emod,Int.emod_eq_zero_of_dvd dv,Int.add_zero,Int.emod_emod,Int.emod_emod]

theorem stage_coprime {x : Nat} {b k : Int} (p : 0<b) (small : b≤x)
    (multiple : product x∣k) (L : Int) : Coprime (k*L-1) b := by
  obtain ⟨j,eq⟩ := Int.dvd_trans (prod_dvd p small) multiple
  exact ⟨-1,j*L,by grind⟩

theorem stage_phase {x : Nat} {b k D : Int} (p : 0<b) (small : b≤x)
    (multiple : product x∣k) (L : Int) (pd : 0<D) (v : Int) :
    ∃ α, 0≤α ∧ α<D ∧ ∀ guard, ∃ σ : Int, 0≤σ ∧ σ<x ∧ σ<2*product x ∧
      ∀ u, (D*((k*L-1)*(σ+2*product x*u)+guard)+α)%b=v%b := by
  obtain ⟨α,lo,hi,request⟩ := ordinary pd p (stage_coprime p small multiple L) v
  refine ⟨α,lo,hi,?_⟩
  intro guard
  obtain ⟨v,vl,vh,ok⟩ := request guard
  obtain ⟨σ,sl,sh,sb,all,_⟩ := phase p small v
  exact ⟨σ,sl,sh,sb,fun u => ok _ ((all u).trans (Int.emod_eq_of_lt vl vh))⟩

end GSH.Mix.Phases
