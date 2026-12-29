module

public import GSH.Reservoir.Radix

@[expose] public section

/-!
Six blocks of the physical count core. The lower addresses
name informed tags, A and R are active and supplementary
blocks. H is the truncation radix and P the passive block.
The final digit is biased by two in radix one hundred.
-/
set_option autoImplicit false
namespace GSH.Reservoir
variable {a b x y z i j u v k t r δ : Int}

structure Sizes where
  G : Int
  A : Int
  R : Int
  H : Int
  P : Int
  wide : 1000000≤G
  ap : 0<A
  rp : 0<R
  hp : 0<H
  pp : 0<P

namespace Sizes
variable (s : Sizes)

def rest := s.A*s.R
def N := s.G*s.rest
def B := s.N*s.H-1
def cap := s.P*100
def order := s.B*s.cap

theorem gp : 0<s.G := by have := s.wide;omega
theorem restPos : 0<s.rest := Int.mul_pos s.ap s.rp
theorem np : 0<s.N := Int.mul_pos s.gp s.restPos
theorem highN : 1000000≤s.N := by
  have := Int.le_of_dvd s.np (show s.G∣s.N from Int.dvd_mul_right ..)
  have := s.wide;omega
theorem highB : 999999≤s.B := by
  have := Int.le_of_dvd (Int.mul_pos s.np s.hp) (Int.dvd_mul_right s.N s.H)
  have := s.highN;unfold B;omega
theorem bp : 0<s.B := by have := s.highB;omega
theorem cp : 0<s.cap := Int.mul_pos s.pp (by decide)
theorem op : 0<s.order := Int.mul_pos s.bp s.cp
theorem factor : s.B∣s.order := Int.dvd_mul_right ..

end Sizes

structure Form where
  addr : Int
  active : Int
  supp : Int
  trunc : Int
  passive : Int
  bias : Int
deriving DecidableEq

namespace Form
variable {s : Sizes} {f g m : Form}

def add (f g : Form) : Form :=
  ⟨f.addr+g.addr,f.active+g.active,f.supp+g.supp,
    f.trunc+g.trunc,f.passive+g.passive,f.bias+g.bias⟩

def rest (s : Sizes) (f : Form) := f.active+s.A*f.supp
def base (s : Sizes) (f : Form) := f.addr+s.G*f.rest s
def low (s : Sizes) (f : Form) := f.base s+s.N*f.trunc
def high (s : Sizes) (f : Form) := f.passive+s.P*f.bias
def enc (s : Sizes) (f : Form) := f.low s+s.B*f.high s

theorem plus (s : Sizes) (f g : Form) :
    (f.add g).enc s=f.enc s+g.enc s := by
  unfold enc low high base rest add
  simp only [Int.mul_add]
  omega

structure Box (s : Sizes) (f : Form) : Prop where
  addr : Digit s.G f.addr
  active : Digit s.A f.active
  supp : Digit s.R f.supp
  trunc : Digit s.H f.trunc
  passive : Digit s.P f.passive
  bias : Digit 100 f.bias

structure Range (s : Sizes) (f : Form) : Prop where
  addr : Signed s.G f.addr
  active : Signed s.A f.active
  supp : Signed s.R f.supp
  trunc : Signed s.H f.trunc
  passive : Signed s.P f.passive
  bias : Signed 100 f.bias

theorem Box.range (h : f.Box s) : f.Range s :=
  ⟨sign h.addr,sign h.active,sign h.supp,sign h.trunc,sign h.passive,sign h.bias⟩

theorem Box.rest (h : f.Box s) : Digit s.rest (f.rest s) :=
  join s.ap h.active h.supp
theorem Box.base (h : f.Box s) : Digit s.N (f.base s) :=
  join s.gp h.addr h.rest
theorem Box.low (h : f.Box s) : Digit (s.N*s.H) (f.low s) :=
  join s.np h.base h.trunc
theorem Box.high (h : f.Box s) : Digit s.cap (f.high s) :=
  join s.pp h.passive h.bias

theorem Range.rest (h : f.Range s) : Signed s.rest (f.rest s) :=
  joinSigned s.ap h.active h.supp
theorem Range.base (h : f.Range s) : Signed s.N (f.base s) :=
  joinSigned s.gp h.addr h.rest
theorem Range.low (h : f.Range s) : -s.B≤f.low s ∧ f.low s≤s.B := by
  have e := joinSigned s.np h.base h.trunc
  unfold Sizes.B Form.low
  unfold Signed at e;omega
theorem Range.high (h : f.Range s) : Signed s.cap (f.high s) :=
  joinSigned s.pp h.passive h.bias

end Form
end GSH.Reservoir

