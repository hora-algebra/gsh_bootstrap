module

public import GSH.Ordinary.Order

@[expose] public section

/-!
Passing from signed tuples to independent integer witnesses. The only
information transmitted by a left tag outside its block is a fixed bias
and ordinary padding. A right witness can use a provisional realization
of the same left tag. Replacing that realization preserves all higher
quotients, hence also the right observations on a genuine agreement.
-/

set_option autoImplicit false
namespace GSH.Ordinary
open Pack Stages
variable {s : Nat} {E : Fin s → Type} {D : Demand s}
    {G : Stages.Report E D 12 0 1}

structure Placement (G : Stages.Report E D 12 0 1) where
  O : Order G.part
  bias : Tag G.part → Int
  valid : ∀ {t x}, G.L t x →
    O.Written x (bias t + O.q t.1 * val x t.1)

namespace Placement
variable (P : Placement G)
abbrev T (_ : Placement G) := Tag G.part
abbrev X (_ : Placement G) := Words G.part

def place (t : P.T) (x : P.X) := P.bias t + P.O.q t.1 * val x t.1

def L (t : P.T) (a : Int) := ∃ x, G.L t x ∧ P.place t x=a

def R (cap : Nat → Int) (t : P.T) (b : Int) (v : Nat → Int) :=
  ∃ x y, G.L t x ∧ G.R t y ∧
    Digit P.O.N (P.place t x+b) ∧ P.O.decode (P.place t x+b)=valSum x y ∧
    ∀ i, v i=(P.place t x+b)%cap i-P.place t x

noncomputable def read (z : Int) := G.read (P.O.decode z)

variable {P} {cap v : Nat → Int} {t u : P.T} {a b z ε : Int}

theorem agree (l : P.L t a) (r : P.R cap t b v) :
    Digit P.O.N (a+b) ∧ P.read (a+b)=G.claim t ∧
    ∀ i, 0<cap i → P.O.top t.1 ∣ cap i → v i=(a+b)%cap i-a := by
  obtain ⟨x,l,rfl⟩ := l
  obtain ⟨x',y,l',r,bounds,seen,caps⟩ := r
  obtain ⟨legal,same,_⟩ := G.agree l r
  have fixed (j : Fin s) (n : j≠t.1) :
      val (valSum x y) j=val (valSum x' y) j := by
    rw [val_add,val_add,val_zero (G.foreign l) n,val_zero (G.foreign l') n]
  have change : P.place t x+b=P.place t x'+b+
      P.O.q t.1*(val (valSum x y) t.1-val (valSum x' y) t.1) := by
    rw [val_add,val_add]
    unfold place
    grind
  obtain ⟨eq,high⟩ := Order.exchange seen legal fixed change
  have N := upper (P.O.top_pos _) P.O.positive (P.O.divides _) high
  refine ⟨range P.O.positive N bounds,?_,?_⟩
  · rw [read,eq]; exact same
  · intro i pos div
    exact (caps i).trans (right_cap (upper (P.O.top_pos _) pos div high.symm))

theorem cross (n : t≠u) (l : P.L t a) (r : P.R cap u b v)
    (low : -10≤ε) (high : ε≤10) (target : z=(a+b+ε)%P.O.N) :
    P.read z=some (⟨t.1,G.label t.1 t.2⟩,⟨u.1,G.label u.1 u.2⟩) := by
  obtain ⟨x,l,rfl⟩ := l
  obtain ⟨x',y,l',r,_,seen,_⟩ := r
  exact G.cross n l r (P.O.tolerance (P.valid l) (P.valid l') seen low high target
    (G.lb l) (G.rb r))

theorem cover (P : Placement G) (cap : Nat → Int) (z : Int)
    (d : Digit P.O.N z) (i : Fin s) (e : E i) (data : D i (past G.part i)) :
    ∃ t a b v, (G.label i t).1=e ∧ G.aux i t=data ∧
      P.L ⟨i,t⟩ a ∧ P.R cap ⟨i,t⟩ b v ∧ a+b=z := by
  obtain ⟨t,x,y,lab,aux,_,l,r,eq,_⟩ :=
    G.cover (P.O.decode z) (P.O.legal z) i e data 0 [] (by simp)
  let a := P.place ⟨i,t⟩ x
  have sum : a+(z-a)=z := by omega
  refine ⟨t,a,z-a,fun j => z%cap j-a,lab,aux,⟨x,l,rfl⟩,⟨x,y,l,r,?_⟩,sum⟩
  rw [sum]
  exact ⟨d,eq.symm,fun _ => rfl⟩

end Placement
end GSH.Ordinary
