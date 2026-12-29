module

public import GSH.Reservoir.Signed

@[expose] public section

/-!
Every integer has a unique canonical form modulo the core
order. The compressed B-radix omits just the single lower
all-maximal prefix.
-/
set_option autoImplicit false
namespace GSH.Reservoir
variable {a b x y z i j u v k t r δ : Int}
variable {s : Sizes} {f g m : Form}

namespace Form

structure Legal (s : Sizes) (f : Form) : Prop extends Box s f where
  extra : f.low s<s.B

theorem Legal.bot (h : f.Legal s) : Digit s.B (f.low s) := ⟨h.toBox.low.1,h.extra⟩
theorem Legal.value (h : f.Legal s) : Digit s.order (f.enc s) := join s.bp h.bot h.toBox.high

end Form
namespace Sizes

def bottom (s : Sizes) (z : Int) := z%s.B
def upper (s : Sizes) (z : Int) := (z/s.B)%s.cap
def core (s : Sizes) (z : Int) := s.bottom z%s.N
def stripe (s : Sizes) (z : Int) := s.core z/s.G

def dec (s : Sizes) (z : Int) : Form where
  addr := s.core z%s.G
  active := s.stripe z%s.A
  supp := s.stripe z/s.A
  trunc := s.bottom z/s.N
  passive := s.upper z%s.P
  bias := s.upper z/s.P

variable (s : Sizes)
theorem bottom_bound (z : Int) : Digit (s.N*s.H) (s.bottom z) := by
  obtain ⟨h,g⟩ := modDigit s.bp z
  have u : s.B+1=s.N*s.H := by unfold B;omega
  exact ⟨h,by unfold bottom;omega⟩

theorem core_bound (z : Int) : Digit s.N (s.core z) := modDigit s.np _
theorem stripe_bound (z : Int) : Digit s.rest (s.stripe z) := quotient s.gp (s.core_bound z)
theorem upper_bound (z : Int) : Digit s.cap (s.upper z) := modDigit s.cp _

theorem dec_rest (z : Int) : (s.dec z).rest s=s.stripe z :=
  Int.emod_add_mul_ediv ..

theorem dec_base (z : Int) : (s.dec z).base s=s.core z := by
  rw [Form.base,s.dec_rest]
  exact Int.emod_add_mul_ediv ..

theorem dec_low (z : Int) : (s.dec z).low s=s.bottom z := by
  rw [Form.low,s.dec_base]
  exact Int.emod_add_mul_ediv ..

theorem dec_high (z : Int) : (s.dec z).high s=s.upper z :=
  Int.emod_add_mul_ediv ..

theorem legal (z : Int) : (s.dec z).Legal s := by
  refine ⟨⟨modDigit s.gp _,modDigit s.ap _,quotient s.ap (s.stripe_bound z),
    quotient s.np (s.bottom_bound z),modDigit s.pp _,quotient s.pp (s.upper_bound z)⟩,?_⟩
  rw [s.dec_low]
  exact (modDigit s.bp _).2

theorem recover (z : Int) : (s.dec z).enc s=z%s.order := by
  rw [Form.enc,s.dec_low,s.dec_high]
  have u : Digit s.order (s.bottom z+s.B*s.upper z) :=
    join s.bp (modDigit s.bp _) (s.upper_bound z)
  have e : s.bottom z+s.B*(z/s.B)=z := Int.emod_add_mul_ediv ..
  have f : s.upper z+s.cap*(z/s.B/s.cap)=z/s.B := Int.emod_add_mul_ediv ..
  rw [←f,Int.mul_add,←Int.mul_assoc,←Int.add_assoc] at e
  exact ((Int.ediv_emod_unique (q:=z/s.B/s.cap) s.op).mpr ⟨e,u⟩).2.symm

theorem repeat_dec (z : Int) : s.dec (z%s.order)=s.dec z := by
  have b := Pack.split (K:=s.cap) (B:=s.B) s.bp (Int.emod_emod z s.order)
  simp only [dec,stripe,core,upper,bottom,b.1,b.2]

theorem exact {f : Form} (l : f.Legal s) : s.dec (f.enc s)=f := by
  have e := access s.bp l.bot (f.high s)
  have u : s.upper (f.enc s)=f.high s :=
    (congrArg (fun t => t%s.cap) e.2).trans (Int.emod_eq_of_lt l.toBox.high.1 l.toBox.high.2)
  have a : s.bottom (f.enc s)=f.low s := e.1
  have b : s.core (f.enc s)=f.base s := by
    rw [core,a];exact (access s.np l.toBox.base _).1
  have c : s.stripe (f.enc s)=f.rest s := by
    rw [stripe,b];exact (access s.gp l.addr _).2
  simp only [dec,a,b,c,u]
  rw [show f.base s%s.G=f.addr from (access s.gp l.addr _).1,
    show f.rest s%s.A=f.active from (access s.ap l.active _).1,
    show f.rest s/s.A=f.supp from (access s.ap l.active _).2,
    show f.low s/s.N=f.trunc from (access s.np l.toBox.base _).2,
    show f.high s%s.P=f.passive from (access s.pp l.passive _).1,
    show f.high s/s.P=f.bias from (access s.pp l.passive _).2]

end Sizes
end GSH.Reservoir

