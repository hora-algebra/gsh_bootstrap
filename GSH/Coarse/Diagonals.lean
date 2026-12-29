module

public import GSH.Coarse.Guard

@[expose] public section

/-!
The placement takes the bias of a requested family and tag. The
guard block lies beneath all module weights. On an agreement even
a variable decomposition in that block preserves every higher
quotient used by the right.
-/
set_option autoImplicit false
namespace GSH.Coarse
open GSH.Ordinary Pack Stages Multiple
variable {s k c : Nat} {δ : Int} {E : Fin s → Type} {D : Demand s}
    {G : Dispatch E D δ k c}

structure Place (G : Dispatch E D δ k c) where
  W : Weights G.part
  Q : Int
  pos : 0<Q
  div : ∀ i, Q∣W.q i
  bias : Tag G.part → Int
  aligned : ∀ t, Q∣bias t
  valid : ∀ {t x}, G.L t x →
    W.Written x (bias t + W.q t.1 * val x t.1)
  guard : Tag G.part → Guard Q

namespace Place
variable (P : Place G)

abbrev T (_ : Place G) := Tag G.part
abbrev X (_ : Place G) := Words G.part

def label (t : P.T) : Alphabet E k := ⟨t.1,G.label t.1 t.2⟩

def value (t : P.T) (x : P.X) := P.bias t + P.W.q t.1 * val x t.1

theorem root (t : P.T) (x : P.X) : P.Q ∣ P.value t x :=
  Int.dvd_add (P.aligned t) (Int.dvd_trans (P.div _) (Int.dvd_mul_right _ _))

def L (t : P.T) (α a : Int) := (P.guard t).L α ∧ ∃ x, G.L t x ∧ P.value t x+α=a

def R (t : P.T) (β b : Int) :=
  (P.guard t).R β ∧ ∃ α x y, (P.guard t).L α ∧ G.L t x ∧ G.R t y ∧
    Digit P.W.N (P.value t x+α+b) ∧
    (P.value t x+α+b)%P.Q=α+β ∧ P.W.decode (P.value t x+α+b)=valSum x y

noncomputable def read (z : Int) := G.read (P.W.decode z)
noncomputable def lists (z : Int) := G.lists (P.W.decode z)

variable {P} {t u : P.T} {a b a' α α' β z ε : Int}

theorem left_change {x x' y : P.X} (l : G.L t x) (l' : G.L t x')
    (r : G.R t y) (matchY : P.W.decode (P.value t x'+α+b)=valSum x' y) :
    P.W.decode (P.value t x+α+b)=valSum x y ∧
      (P.value t x+α+b)/P.W.top t.1=(P.value t x'+α+b)/P.W.top t.1 := by
  have legal := (G.agree l r).1
  have fixed (j : Fin s) (n : j≠t.1) :
      val (valSum x y) j=val (valSum x' y) j := by
    rw [val_add,val_add,val_zero (G.foreign l) n,val_zero (G.foreign l') n]
  have diff : P.value t x+α+b=P.value t x'+α+b+
      P.W.q t.1*(val (valSum x y) t.1-val (valSum x' y) t.1) := by
    rw [val_add,val_add]
    unfold value
    grind
  exact Weights.exchange matchY legal fixed diff

theorem change {x x' y : P.X} (l : G.L t x) (l' : G.L t x')
    (r : G.R t y) (g : (P.guard t).L α) (v : (P.guard t).R β)
    (hit : (P.value t x'+α'+b)%P.Q=α'+β)
    (matchY : P.W.decode (P.value t x'+α'+b)=valSum x' y) :
    P.W.decode (P.value t x+α+b)=valSum x y ∧
    (P.value t x+α+b)/P.W.top t.1=(P.value t x'+α'+b)/P.W.top t.1 := by
  have div := Int.dvd_trans (P.div t.1) (Int.dvd_mul_right _ (G.part t.1).width)
  obtain ⟨new,eq⟩ := shift (W:=P.W) P.pos P.div hit ((P.guard t).good g v)
  rw [show P.value t x'+α'+b+(α-α')=P.value t x'+α+b by omega] at new eq
  have exchange := left_change l l' r (new.trans matchY)
  exact ⟨exchange.1,exchange.2.trans (upper P.pos (P.W.top_pos _) div eq)⟩

theorem accord (l : P.L t α a) (r : P.R t β b) :
    Digit P.W.N (a+b) ∧ (a+b)%P.Q=α+β ∧ P.read (a+b)=G.claim t ∧
    P.lists (a+b)=G.proposed t ∧ omits (G.claim t) (P.label t) := by
  obtain ⟨g,x,l,rfl⟩ := l
  obtain ⟨v,α',x',y,_,l',r,bounds,hit,see⟩ := r
  have same := change l l' r g v hit see
  have N := upper (P.W.top_pos _) P.W.positive (P.W.divides _) same.2
  have rem := (lower P.pos hit ((P.guard t).good g v)).2
  rw [show P.value t x'+α'+b+(α-α')=P.value t x'+α+b by omega] at rem
  have keep (x : P.X) : (P.value t x+α+b)%P.Q=(α+b)%P.Q := by
    rw [Int.add_assoc,Int.add_emod,Int.emod_eq_zero_of_dvd (P.root _ _),
      Int.zero_add,Int.emod_emod]
  rw [keep] at rem
  refine ⟨range P.W.positive N bounds,(keep x).trans rem,?_,?_,(G.agree l r).2.2⟩
  · rw [read,same.1]
    exact (G.agree l r).2.1
  · rw [lists,same.1]
    exact G.provided l r

end Place
end GSH.Coarse
