module

public import GSH.Multiple.Enhanced

@[expose] public section

/-!
The two bit tests of §7.6. They use the same word of bits, with two
count tables. On agreement, supplying the tables on the left suffices
for recovery on the right, including when the two tests differ.
-/

set_option autoImplicit false
namespace GSH.Multiple
open Count Signals Pack
variable {C D : Type} {l k : Nat} {δ : Int}

def narrow (δ : Int) := δ/3
def radius (δ : Int) (wide : Bool) := if wide then δ else narrow δ

theorem nonneg (p : 0≤δ) (wide : Bool) : 0≤radius δ wide := by
  unfold radius narrow
  split <;> omega

theorem smaller (p : 0≤δ) (wide : Bool) : radius δ wide≤δ := by
  unfold radius narrow
  split <;> omega

theorem double (p : 0≤δ) : narrow δ+narrow δ≤δ := by unfold narrow; omega

theorem loosen {m r s x y : Int} (n : r≤s) (c : Close m r x y) : Close m s x y := by
  obtain ⟨e,a,b,q⟩ := c
  exact ⟨e,by omega,by omega,q⟩

theorem classify_hit {M : Palette C δ} {u : Int} {a : C}
    (p : classify M u=some a) : Close M.B δ (M.mark a) u := by
  unfold classify at p
  split at p
  · next t =>
    have eq := Option.some.inj p
    rw [←eq]
    exact t.choose_spec
  · contradiction

theorem popular_incl {u v : Pattern C l} {a : C}
    (kept : ∀ j, u j=some a → v j=some a)
    (p : popular u a) : popular v a := by
  apply Nat.le_trans p
  apply Nat.mul_le_mul_left
  apply Count.mono
  intro j _
  by_cases eq : u j=some a
  · rw [yes eq,yes (kept j eq)]; exact Nat.le_refl _
  · rw [no eq]; exact Nat.zero_le _

namespace Tests
variable (G : Layout C D δ k)

def palette (wide : Bool) : Palette C (radius δ wide) where
  B := G.pal.B
  pos := G.pal.pos
  mark := G.pal.mark
  digit := G.pal.digit
  sep := fun a b h => G.pal.sep a b (loosen (Int.add_le_add
    (smaller G.hδ wide) (smaller G.hδ wide)) h)

noncomputable def pattern (z : G.X) (wide : Bool) : Pattern C G.A.l :=
  fun j => classify (palette G wide) (z (G.bit j))

noncomputable def one (t : G.T) (x : G.X) (wide : Bool) : Pattern C G.A.l :=
  fun j => classify (palette G wide) (x (G.bit j)+G.pal.mark (G.lab t))

def heavy (wide : Bool) (z : G.X) (a : C) := popular (pattern G z wide) a

theorem bounded (wide : Bool) (z : G.X) : Mix.Small (heavy G wide z) 4 :=
  popular_list G.hc G.A.pos (pattern G z wide)

variable {G} {t u : G.T} {x y z : G.X} {a : C}

theorem inclusion (h : ∀ j, Close (G.base.B j) (narrow δ) (x j) (z j))
    (p : heavy G false x a) : heavy G true z a := by
  apply popular_incl _ p
  intro j eq
  have g : Close G.pal.B (narrow δ) (G.pal.mark a) (x (G.bit j)) :=
    classify_hit (M:=palette G false) eq
  have q : Close G.pal.B (narrow δ) (x (G.bit j)) (z (G.bit j)) := h _
  exact classify_eq (palette G true) (loosen (double G.hδ) (g.trans q))

theorem detect (n : t≠u) (l : G.L t x) (r : G.R u y)
    (h : ∀ j, Close (G.base.B j) (narrow δ) (x j+y j) (z j)) :
    heavy G false z (G.lab u) := by
  apply diff_implies _ (G.A.apart n)
  intro j e f
  have g := h (G.bit j)
  rw [Layout.zero_bit l.1 e,Layout.one_bit r.1 f,Int.zero_add] at g
  exact classify_eq (palette G false) g

theorem from_left (r : G.R t y) (x : G.X) (wide : Bool) :
    want (one G t x wide) (G.A.bits t) =
      want (pattern G (valSum x y) wide) (G.A.bits t) := by
  apply want_eq
  intro j hj
  simp only [one,pattern,valSum,Layout.one_bit r.1 hj]

theorem counts (l : G.L t x) (r : G.R t y) (wide : Bool)
    {table : Table C G.A.l} (h : table=want (one G t x wide) (G.A.bits t)) (a : C) :
    hits (pattern G (valSum x y) wide) a =
      (table a).val + partialHits (pattern G y wide) (G.A.bits t) false a := by
  rw [h]
  apply Eq.symm
  apply hits_split
  · intro j hj
    simp only [one,pattern,valSum,Layout.one_bit r.1 hj]
  · intro j hj
    simp only [pattern,valSum,Layout.zero_bit l.1 hj,Int.zero_add]

end Tests
end GSH.Multiple
