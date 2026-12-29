module

public import GSH.Mix.Cyclic

@[expose] public section

/-!
Euclidean and CRT facts required for the phase calculations. No
additional number-theory library is used.
-/

set_option autoImplicit false
namespace GSH.Mix.Residues

theorem bezoutNat (m n : Nat) :
    ∃ a b : Int, (Nat.gcd m n : Int) = a*m+b*n := by
  induction m using Nat.strongRecOn generalizing n with
  | ind m ih =>
    by_cases zero : m=0
    · exact ⟨0,1,by simp [zero]⟩
    obtain ⟨a,b,eq⟩ := ih (n % m) (Nat.mod_lt _ (by omega)) m
    refine ⟨b-a*((n:Int)/(m:Int)),a,?_⟩
    rw [Nat.gcd_rec,eq,Int.natCast_emod]
    have e := Int.mul_ediv_add_emod (n:Int) (m:Int)
    grind

theorem bezout {m n : Int} (pm : 0 ≤ m) (pn : 0 ≤ n) :
    ∃ a b : Int, (Int.gcd m n : Int) = a*m+b*n := by
  obtain ⟨a,b,eq⟩ := bezoutNat m.natAbs n.natAbs
  rw [Int.natAbs_of_nonneg pm,Int.natAbs_of_nonneg pn] at eq
  exact ⟨a,b,eq⟩

variable {m n d x y : Int}

def Coprime (m n : Int) := ∃ a b : Int, a*m+b*n=1

theorem coprime_of_gcd (pm : 0 ≤ m) (pn : 0 ≤ n) (h : Int.gcd m n=1) :
    Coprime m n := by
  obtain ⟨a,b,eq⟩ := bezout pm pn
  exact ⟨a,b,by omega⟩

theorem Coprime.combine (h : Coprime m n) (x y : Int) :
    ∃ z, (∃ k, z=x+k*m) ∧ (∃ k, z=y+k*n) := by
  obtain ⟨a,b,eq⟩ := h
  refine ⟨x+((y-x)*a)*m,⟨_,rfl⟩,⟨(x-y)*b,?_⟩⟩
  grind

theorem Coprime.crt (h : Coprime m n) (x y : Int) :
    ∃ z, z%m=x%m ∧ z%n=y%n := by
  obtain ⟨z,⟨u,e1⟩,⟨v,e2⟩⟩ := h.combine x y
  refine ⟨z,?_,?_⟩
  · rw [e1,Int.add_mul_emod_self_right]
  · rw [e2,Int.add_mul_emod_self_right]

theorem Coprime.product (h : Coprime m n) (k : Coprime m d) : Coprime m (n*d) := by
  obtain ⟨a,b,e⟩ := h
  obtain ⟨u,v,f⟩ := k
  exact ⟨a+b*n*u,b*v,by grind⟩


theorem difference {x y m : Int} (near : x%m=y%m) : ∃ k, x=y+k*m := by
  have h := Int.mul_ediv_add_emod x m
  have h' := Int.mul_ediv_add_emod y m
  refine ⟨x/m-y/m,?_⟩
  rw [Int.sub_mul,Int.mul_comm (x/m),Int.mul_comm (y/m)]
  omega

/-- A physical displacement Da+α can realize the desired class if
the proposed remainder is compatible modulo gcd(D,m). -/
theorem linear {D α t : Int} (pd : 0<D) (pm : 0<m)
    (compatible : α%(Int.gcd D m : Int)=t%(Int.gcd D m : Int)) :
    ∃ a, (D*a+α)%m=t%m := by
  obtain ⟨u,v,bez⟩ := bezout (Int.le_of_lt pd) (Int.le_of_lt pm)
  obtain ⟨k,h⟩ := difference compatible.symm
  refine ⟨k*u,?_⟩
  have eq : D*(k*u)+α=t+(-k*v)*m := by grind
  rw [eq,Int.add_mul_emod_self_right]

theorem continues {D α t a b : Int} (ok : (D*a+α)%m=t%m)
    (same : a%m=b%m) : (D*b+α)%m=t%m := by
  obtain ⟨k,eq⟩ := difference same.symm
  have h : D*b+α=D*a+α+(D*k)*m := by grind
  rwa [h,Int.add_mul_emod_self_right]


theorem down (h : x%m=y%m) (div : n ∣ m) : x%n=y%n := by
  rw [←Int.emod_emod_of_dvd x div,h,Int.emod_emod_of_dvd _ div]

theorem congr_add {u v : Int} (h : x%m=y%m) (g : u%m=v%m) :
    (x+u)%m=(y+v)%m := by
  rw [Int.add_emod,h,g,←Int.add_emod]

theorem congr_sub {u v : Int} (h : x%m=y%m) (g : u%m=v%m) :
    (x-u)%m=(y-v)%m := by
  rw [Int.sub_emod,h,g,←Int.sub_emod]

theorem congr_mul {u v : Int} (h : x%m=y%m) (g : u%m=v%m) :
    (x*u)%m=(y*v)%m := by
  rw [Int.mul_emod,h,g,←Int.mul_emod]

theorem in_band (p : 0<m) (L r : Int) : ∃ x, L≤x ∧ x<L+m ∧ x%m=r%m := by
  have lo := Int.emod_nonneg (r-L) (Int.ne_of_gt p)
  have hi := Int.emod_lt_of_pos (r-L) p
  refine ⟨L+(r-L)%m,by omega,by omega,?_⟩
  rw [Int.add_emod,Int.emod_emod,←Int.add_emod]
  congr 1
  omega

theorem Coprime.symm (h : Coprime m n) : Coprime n m := by
  obtain ⟨a,b,e⟩ := h
  exact ⟨b,a,by omega⟩

theorem Coprime.part (h : Coprime m n) (a : d ∣ n) : Coprime m d := by
  obtain ⟨u,v,e⟩ := h
  obtain ⟨k,eq⟩ := a
  exact ⟨u,v*k,by grind⟩

theorem Coprime.scale (h : Coprime m n) (y : Int) :
    ∃ a, (m*a)%n=y%n := by
  obtain ⟨u,v,e⟩ := h
  refine ⟨y*u,?_⟩
  rw [show m*(y*u)=y+(-y*v)*n by grind,Int.add_mul_emod_self_right]

theorem Coprime.cancel (h : Coprime m n) (near : (m*x)%n=(m*y)%n) :
    x%n=y%n := by
  obtain ⟨u,v,e⟩ := h
  obtain ⟨k,eq⟩ := difference near
  rw [show x=y+(u*k+v*(x-y))*n by grind,Int.add_mul_emod_self_right]

theorem Coprime.join (h : Coprime m n) (a : x%m=y%m) (b : x%n=y%n) :
    x%(m*n)=y%(m*n) := by
  obtain ⟨k,e⟩ := difference a
  obtain ⟨j,f⟩ := difference b
  obtain ⟨u,v,q⟩ := h
  rw [show x=y+(u*j+v*k)*(m*n) by grind,Int.add_mul_emod_self_right]

variable {I : Type}
def mulAll (r : I → Int) : List I → Int
  | [] => 1
  | x :: xs => r x * mulAll r xs

theorem mulAll.factor {r : I → Int} {l : List I} {i : I} (h : i ∈ l) :
    r i ∣ mulAll r l := by
  induction l with
  | nil => simp at h
  | cons j js ih =>
    rcases List.mem_cons.mp h with eq | tail
    · subst j
      exact Int.dvd_mul_right _ _
    · exact Int.dvd_trans (ih tail) (Int.dvd_mul_left _ _)

theorem mulAll.positive {r : I → Int} {l : List I}
    (all : ∀ i, i ∈ l → 0 < r i) : 0 < mulAll r l := by
  induction l with
  | nil => simp [mulAll]
  | cons j js ih =>
    exact Int.mul_pos (all _ (by simp)) (ih (fun i h => all _ (by simp [h])))

theorem Coprime.all {r : I → Int} {l : List I}
    (h : ∀ i, i ∈ l → Coprime m (r i)) : Coprime m (mulAll r l) := by
  induction l with
  | nil => exact ⟨0,1,by simp [mulAll]⟩
  | cons j js ih =>
    exact (h j (by simp)).product (ih (fun i a => h _ (by simp [a])))

theorem simultaneous {r : I → Int} {l : List I}
    (sep : l.Pairwise (fun i j => Coprime (r i) (r j)))
    (t : I → Int) :
    ∃ z, ∀ i, i ∈ l → z%(r i)=t i%(r i) := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons j js ih =>
    obtain ⟨all,tail⟩ := List.pairwise_cons.mp sep
    obtain ⟨v,hit⟩ := ih tail
    obtain ⟨z,here,there⟩ := (Coprime.all all).crt (t j) v
    refine ⟨z,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with eq | past
    · exact eq.symm ▸ here
    · exact (down there (mulAll.factor past)).trans (hit i past)

theorem gcd_pos (p : 0<m) (n : Int) : 0<(Int.gcd m n : Int) := by
  obtain ⟨z,f⟩ := Int.gcd_dvd_left m n
  by_cases zero : (Int.gcd m n : Int)=0
  · rw [zero,Int.zero_mul] at f
    omega
  omega

end GSH.Mix.Residues
