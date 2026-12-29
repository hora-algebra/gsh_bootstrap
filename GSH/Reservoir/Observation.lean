module

public import GSH.Reservoir.Segment

@[expose] public section

/-!
The separate-bank reading on an active agreement. For a
viable address, both endpoint tests in the carry calculation
can use the least digit itself. All other addresses are
rejected before any shifted active test is read.
-/
set_option autoImplicit false
namespace GSH.Reservoir
variable {a b x y z i j u v k t r δ : Int}
variable {s : Sizes} {f g m : Form}
open Mix.Projection

namespace Form
variable {s : Sizes} {f : Form}

def away (s : Sizes) (f : Form) := 20<f.addr ∧ f.addr<s.G-20

theorem margins (h : f.Box s) :
    f.addr≤f.base s ∧ f.base s+s.G-f.addr≤s.N := by
  have l := h.rest.1
  have u := h.rest.2
  have v := Int.mul_nonneg (Int.le_of_lt s.gp) l
  have p := Int.mul_le_mul_of_nonneg_left (show f.rest s+1≤s.rest by omega)
      (Int.le_of_lt s.gp)
  rw [Int.mul_add,Int.mul_one] at p
  unfold base Sizes.N
  omega

theorem ends (h : f.Box s) (e : f.away s) :
    Bank.SameEnds s.N (f.base s) f.addr := by
  have a := margins h
  have b := s.gp
  have c := h.base
  have d := h.addr
  unfold Digit away at *
  exact ⟨by omega,by omega,by omega,by omega,by intros;omega,by intros;omega⟩

theorem closeAddr (h : f.Box s) (e : ¬f.away s) (a : -10≤t) (b : t≤10) :
    Close s.G 200 (s.project (f.base s+t)).addr 0 := by
  change Close s.G 200 ((f.base s+t)%s.G) 0
  rw [Int.add_emod,show f.base s%s.G=f.addr from (access s.gp h.addr _).1,
    Int.add_emod_emod]
  have u := h.addr
  unfold Digit away at *
  by_cases l : f.addr≤20
  · refine ⟨-(f.addr+t),by omega,by omega,?_⟩
    rw [Int.emod_add_emod,show f.addr+t+ -(f.addr+t)=0 by omega]
  · refine ⟨s.G-(f.addr+t),by omega,by omega,?_⟩
    rw [Int.emod_add_emod,show f.addr+t+(s.G-(f.addr+t))=s.G by omega,Int.emod_self,Int.zero_emod]

end Form

structure Driver (s : Sizes) (Q : Int) where
  L : Int
  wide : 2≤s.H
  pos : 0<Q
  slope : 0<L
  relation : s.H=Q*L

namespace Driver
variable {Q : Int} (d : Driver s Q) {w : Int}

def bank : Bank where
  Q := Q
  L := d.L
  H := s.H
  N := s.N
  B := s.B
  qpos := d.pos
  lpos := d.slope
  npos := by have := s.highN;omega
  large := by
    have h := Int.mul_le_mul_of_nonneg_left d.wide (Int.le_of_lt s.np)
    rw [Int.mul_comm s.N 2] at h
    have := s.highN;unfold Sizes.B;omega
  mul := d.relation
  dropped := by rw [Sizes.B,Int.mul_comm]

def change (addr trunc b : Int) := ((trunc+b*d.L)*s.N+addr)/s.B

theorem point (l : f.Legal s) (eq : w=Q*f.low s+b+j*s.B)
    (small : -(2*Q)≤b ∧ b≤2*Q) :
    ∃ k, -4≤k ∧ k≤4 ∧ d.bank.read w=(f.base s+k)%s.N ∧
      (f.away s → d.change f.addr f.trunc b=k) := by
  obtain ⟨k,g,h,i,p⟩ := d.bank.exact_active eq
    (show f.low s=f.trunc*s.N+f.base s by rw [Form.low,Int.mul_comm f.trunc];omega)
    l.bot small
  exact ⟨k,g,h,i,fun e => p f.addr (Form.ends l.toBox e)⟩

end Driver
end GSH.Reservoir

