module

public import GSH.Reservoir.Canonical

@[expose] public section

/-!
Only a bounded profile of the large blocks is used in the
omission and extrema assertions. The address, truncation
digit and final bias are known on the right.
-/
set_option autoImplicit false
namespace GSH.Reservoir
variable {a b x y z i j u v k t r δ : Int}
variable {s : Sizes} {f g m : Form}

abbrev Profile := LowPulse.Extreme
def profile (w a : Int) : Profile := fun t => decide (a=if t then w-1 else 0)

structure Summary where
  addr : Int
  active : Profile
  supp : Profile
  trunc : Int
  passive : Profile
  bias : Int

def Form.record (s : Sizes) (f : Form) : Summary :=
  ⟨f.addr,profile s.A f.active,profile s.R f.supp,f.trunc,profile s.P f.passive,f.bias⟩

def Summary.tail (s : Sizes) (r : Summary) :=
  r.active true=true ∧ r.supp true=true ∧ r.trunc=s.H-1

def Summary.permitted (s : Sizes) (r : Summary) :=
  ¬(r.addr=s.G-1 ∧ r.tail s)

def Summary.first (r : Summary) :=
  r.addr=0 ∧ r.active false=true ∧ r.supp false=true ∧
  r.trunc=0 ∧ r.passive false=true ∧ r.bias=0

def Summary.last (s : Sizes) (r : Summary) :=
  r.addr=s.G-2 ∧ r.tail s ∧ r.passive true=true ∧ r.bias=99

namespace Form
variable {s : Sizes} {f : Form}

theorem Box.tail (h : f.Box s) (t : Int) (e : t=1 ∨ t=2) :
    f.low s=s.N*s.H-t ↔ f.addr=s.G-t ∧ (f.record s).tail s := by
  have p := s.wide
  have q := s.highN
  have r := h.rest
  have b := h.base
  have v := h.addr
  have u := h.trunc
  have endpoint {x y m n : Int} (wide : 2≤m) (a : Digit m x) (d : Digit n y) :
      x+m*y=m*n-t ↔ x=m-t ∧ y=n-1 := by
    constructor
    · intro eq
      have g := Int.mul_le_mul_of_nonneg_left (show y+1≤n by have := d.2;omega)
        (show 0≤m by omega)
      rw [Int.mul_add,Int.mul_one] at g
      have h : Digit m (m-t) := by unfold Digit;omega
      have b : x+m*y=m-t+m*(n-1) := by rw [Int.mul_sub,Int.mul_one];omega
      have k := access (show 0<m by omega) a y
      have p := access (show 0<m by omega) h (n-1)
      rw [b] at k
      exact ⟨k.1.symm.trans p.1,k.2.symm.trans p.2⟩
    · rintro ⟨rfl,rfl⟩;rw [Int.mul_sub,Int.mul_one];omega
  have low : f.low s=s.N*s.H-t ↔ f.base s=s.N-t ∧ f.trunc=s.H-1 :=
    endpoint (by omega) b u
  have bot : f.base s=s.N-t ↔ f.addr=s.G-t ∧ f.rest s=s.rest-1 :=
    endpoint (by omega) v r
  have mid : f.rest s=s.rest-1 ↔ f.active=s.A-1 ∧ f.supp=s.R-1 :=
    Reservoir.last s.ap h.active h.supp
  rw [low,bot,mid]
  simp [record,Summary.tail,profile,and_assoc]

theorem Box.legal (h : f.Box s) : f.Legal s ↔ (f.record s).permitted s := by
  have c := h.tail 1 (Or.inl rfl)
  have u := h.low.2
  unfold Summary.permitted
  change _ ↔ ¬(f.addr=s.G-1 ∧ _)
  rw [←c]
  exact ⟨fun k => by have := k.extra;unfold Sizes.B at this;omega,
    fun k => ⟨h,by unfold Sizes.B;omega⟩⟩

theorem Legal.first (h : f.Legal s) : f.enc s=0 ↔ (f.record s).first := by
  have d : f.enc s=0 ↔ f.low s=0 ∧ f.high s=0 := zero s.bp h.bot h.toBox.high
  have l : f.low s=0 ↔ f.base s=0 ∧ f.trunc=0 := zero s.np h.toBox.base h.trunc
  have g : f.base s=0 ↔ f.addr=0 ∧ f.rest s=0 := zero s.gp h.addr h.toBox.rest
  have r : f.rest s=0 ↔ f.active=0 ∧ f.supp=0 := zero s.ap h.active h.supp
  have u : f.high s=0 ↔ f.passive=0 ∧ f.bias=0 := zero s.pp h.passive h.bias
  rw [d,l,g,r,u]
  simp [record,Summary.first,profile,and_assoc]

theorem Legal.last (h : f.Legal s) : f.enc s=s.order-1 ↔ (f.record s).last s := by
  have d : f.enc s=s.order-1 ↔ f.low s=s.B-1 ∧ f.high s=s.cap-1 :=
    Reservoir.last s.bp h.bot h.toBox.high
  have u : f.high s=s.cap-1 ↔ f.passive=s.P-1 ∧ f.bias=99 :=
    Reservoir.last s.pp h.passive h.bias
  rw [d,u,show s.B-1=s.N*s.H-2 by unfold Sizes.B;omega,h.toBox.tail 2 (Or.inr rfl)]
  simp [record,Summary.last,profile,and_assoc]

end Form
end GSH.Reservoir

