module

public import GSH.CountSupply.High

@[expose] public section

/-!
One of the two exposure colors works uniformly for all
prescribed period classes on the same count. This selection
is independent of the registered angular tag.
-/
set_option autoImplicit false
namespace GSH.CountClock
noncomputable section
open Classical Counter
variable {D E H X U : Type} {c : Nat}
    {n m u v w x y z q a b ξ η : Int}
variable {p : Plan E H X} {v₀ : Name D E H}
    {d : D} {e : E} {h : H} {j : X}

open Mix
namespace Plan
variable (p)

def tint (v : Bool) := if v then p.bottom.T/2 else p.bottom.T/4

theorem central (v : Bool) : Gates.Center p.bottom.T (p.tint v) := by
  have := p.bottom.center
  cases v <;> simp [Gates.Center,tint] <;> omega

def usable (n : Int) (v : Bool) :=
  ∀ ξ, Carry.Close p.bottom.T ξ (p.tint v) (p.bottom.T/1000) → p.Y<(n%p.W-ξ)%p.bottom.T

theorem shade (n : Int) : ∃ v, p.usable n v := by
  obtain ⟨a,e,h⟩ := p.bottom.color (n%p.W)
  have k : p.tint false=a ∨ p.tint true=a := by
    unfold Gates.Center at e
    simp only [tint,Bool.false_eq_true,↓reduceIte]
    omega
  rcases k with j|j
  · exact ⟨false,by rw [usable,j];exact h⟩
  · exact ⟨true,by rw [usable,j];exact h⟩

theorem highChoice (h : H) (z : Int) (s : p.legal h) (c : p.usable n (p.tinted h)) :
    ∃ ξ, Digit p.W ξ ∧ ξ%p.B=z%p.B ∧ p.priority h ξ ∧ p.Y<(n%p.W-ξ)%p.bottom.T := by
  have sz : 1000*p.B≤p.bottom.T := by
    have := p.bottom.large;have := p.bottom.xn;have := p.bottom.yn;omega
  obtain ⟨x,g,l,k,u⟩ :=
    Gates.every_class p.bottom.bp sz (p.central (p.tinted h)) z
  obtain ⟨ξ,d,m,t⟩ := p.bottom.crt p.wp p.wide x (p.bottom.name h)
  have t₀ := p.bottom.tp
  have r : ξ%p.bottom.T=x := by rw [m,Int.emod_eq_of_lt (by omega) (by omega)]
  obtain ⟨b,f⟩ := p.bottom.ample p.wide d (by omega) (by omega)
  have near := (Carry.Close.of_eq_mod m).trans u
  rw [Int.zero_add] at near
  have := p.bottom.valid h
  have := p.bottom.xn
  exact ⟨ξ,d,(Residues.down m p.bottom.div).trans g,
    ⟨s,b,f,t.trans (Int.emod_eq_of_lt (by omega) (by omega)),near⟩,c ξ near⟩

end Plan
namespace Machine
variable {M : Machine p D U c}

theorem request (h : H) (z : Int)
    (plain : p.plain (p.tag h)=M.s.plain n)
    (s : p.legal h) (c : p.usable n (p.tinted h)) :
    ∃ ξ, ξ%p.B=z%p.B ∧ p.demand (D:=D) (.inr h) (M.s.mode n) n ξ := by
  obtain ⟨ξ,f,k,t,q⟩ := p.highChoice h z s c
  refine ⟨ξ,k,⟨⟨f,fun _ => Int.lt_of_le_of_lt p.bottom.xn t.2.1⟩,t,q⟩,?_⟩
  intro e
  have lo : M.s.theta n<0 := Int.lt_of_not_ge fun a => e ((M.s.ordinary n).mpr a)
  change p.plain (p.tag h)=true
  rw [plain,Scale.plain]
  exact decide_eq_true (by omega)

end Machine
end
end GSH.CountClock

