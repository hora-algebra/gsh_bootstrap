module

public import GSH.Addresses.Thin
public import GSH.Mix.Cyclic

@[expose] public section

/-!
For guards use an even u=2h, with h much larger than
the eventual radius r₂. The scalable foreign pair has
ordinary sum equal to the full digit range [0,14h).
Put D=V-U. The r-neighborhood of D misses a translate of
a whole h-cell whenever 2r<h.
-/
set_option autoImplicit false
namespace GSH.Addresses
noncomputable section
open Classical Mix
variable {I : Type} {l : List I} {k : Nat} {x y : I}
open Carry
variable {a b h r z w u v : Int}


def U (h a : Int) := a=0 ∨ a=2*h ∨ a=6*h
def V (h b : Int) := (0≤b ∧ b<2*h) ∨ (4*h≤b ∧ b<8*h)

theorem valid (pos : 0<h) (u : U h a) : 0≤a ∧ a<14*h := by
  unfold U at u
  omega

theorem safe (_pos : 0<h) (u : U h a) (v : V h b) :
    0≤a+b ∧ a+b<14*h := by
  unfold U at u
  unfold V at v
  omega

theorem split (_pos : 0<h) (lo : 0≤z) (hi : z<14*h) :
    ∃ a b, U h a ∧ V h b ∧ a+b=z := by
  by_cases t : z<2*h
  · exact ⟨0,z,.inl rfl,.inl ⟨lo,t⟩,by omega⟩
  by_cases k : z<4*h
  · exact ⟨2*h,z-2*h,.inr (.inl rfl),.inl (by omega),by omega⟩
  by_cases v : z<8*h
  · exact ⟨0,z,.inl rfl,.inr (by omega),by omega⟩
  by_cases e : z<10*h
  · exact ⟨2*h,z-2*h,.inr (.inl rfl),.inr (by omega),by omega⟩
  exact ⟨6*h,z-6*h,.inr (.inr rfl),.inr (by omega),by omega⟩

def Vplus (h r x : Int) := ∃ b, V h b ∧ Close (14*h) x b r
def Dplus (h r x : Int) := ∃ a, U h a ∧ Vplus h r (x+a)

theorem includeV (e : Vplus h r z) : Dplus h r z :=
  ⟨0, .inl rfl, by rw [Int.add_zero];exact e⟩

theorem carry {m t : Int} (pos : 0<m) (small : -m<t ∧ t<m)
    (e : t=a*m) : t=0 := by
  by_cases l : a<0
  · have v := Int.mul_le_mul_of_nonneg_right (show a≤ -1 by omega) (Int.le_of_lt pos)
    rw [Int.neg_mul,Int.one_mul] at v
    omega
  by_cases k : 1≤a
  · have v := Int.mul_le_mul_of_nonneg_right k (Int.le_of_lt pos)
    rw [Int.one_mul] at v
    omega
  rw [e,show a=0 by omega,Int.zero_mul]

theorem interior {m : Int} (pos : 0<m) (a₀ : r<a)
    (a₁ : a<m-r) (b₀ : 0≤b) (b₁ : b<m) (d : Close m a b r) :
    -r≤a-b ∧ a-b≤r := by
  obtain ⟨k,l,h⟩ := d
  have u := carry pos (a:=k) (t:=k*m) (by omega) rfl
  omega

theorem empty (pos : 0≤r) (size : 2*r<h)
    (d : 10*h+r<z ∧ z<12*h-r) : ¬Dplus h r z := by
  rintro ⟨a,u,b,v,t⟩
  have big : 0<14*h := by omega
  unfold V at v
  by_cases e : a=6*h
  · have n := t.offset (-1)
    rw [Int.neg_mul,Int.one_mul] at n
    have := interior big (by omega) (by omega) (by omega) (by omega) n
    omega
  unfold U at u
  have := interior big (by omega) (by omega) (by omega) (by omega) t
  omega

theorem blind (pos : 0≤r) (size : 2*r<h) (x : Int) :
    ∃ i : Fin 14, ¬Dplus h r (x-i.val*h) := by
  let y := x - (10*h+r+1)
  have ph : 0<h := by omega
  let d := y/h
  let i : Fin 14 := ⟨(d%14).toNat,by omega⟩
  have ie : (i.val:Int)=d%14 := by change ((d%14).toNat:Int)=d%14;omega
  have u : x-i.val*h + (-(d/14))*(14*h)=10*h+r+1+y%h := by
    rw [ie,Int.neg_mul,←Int.mul_assoc]
    have l := Int.emod_add_mul_ediv d 14
    rw [Int.mul_comm 14] at l
    have v := Int.mul_ediv_add_emod y h
    rw [Int.mul_comm] at v
    have eq : d%14*h+d/14*14*h=d*h := by rw [←Int.add_mul,l]
    change d*h + y%h=x-(10*h+r+1) at v
    omega
  refine ⟨i,?_⟩
  rintro ⟨a,v,b,w,t⟩
  have e := t.offset (-(d/14))
  rw [Int.add_right_comm,u] at e
  have lo := Int.emod_nonneg y (Int.ne_of_gt ph)
  have hi := Int.emod_lt_of_pos y ph
  exact empty pos size (z:=10*h+r+1+y%h) (by omega) ⟨a,v,b,w,e⟩

end
end GSH.Addresses

