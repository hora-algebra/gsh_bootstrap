module

public import GSH.Ordinary.Blocks
public import GSH.Stages.Interface

@[expose] public section

/-!
Packing across a sequence of nonoverlapping blocks, with arbitrary
ordinary padding. Each block consists of the reporting digits of its part.
-/

set_option autoImplicit false
namespace GSH.Ordinary
open Pack Stages
variable {s : Nat} {p : Parts s}

structure Order (p : Parts s) where
  N : Int
  q : Fin s → Int
  positive : 0<N
  pos : ∀ i, 0<q i
  divides : ∀ i, q i*(p i).width ∣ N
  prior : ∀ i j, i<j → q i*(p i).width ∣ q j

def val (x : Words p) (i : Fin s) :=
  value (p i).base (block x i) (p i).seq

def Legal (x : Words p) := ∀ j, Digit ((base p).B j) (x j)
def Bounded (x : Words p) := ∀ j, Signed ((base p).B j) (x j)
def Only (x : Words p) (i : Fin s) := ∀ j : Pos p, j.1≠i → x j=0

theorem val_add (x y : Words p) (i : Fin s) :
    val (valSum x y) i=val x i+val y i := Pack.add ..

theorem val_digit {x : Words p} (h : Legal x) (i : Fin s) :
    Digit (p i).width (val x i) :=
  Pack.valid _ (x:=block x i) (fun j => h ⟨i,j⟩) _

theorem val_signed {x : Words p} (h : Bounded x) (i : Fin s) :
    Signed (p i).width (val x i) :=
  Pack.signed _ (x:=block x i) (fun j => h ⟨i,j⟩) _

theorem val_zero {x : Words p} {i j : Fin s} (h : Only x i) (n : j ≠ i) :
    val x j=0 := by
  have eq : ∀ l, value (p j).base (block x j) l=0 := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih =>
      rw [value,ih,Int.mul_zero,Int.add_zero]
      exact h ⟨j,b⟩ n
  exact eq _

namespace Order
variable (O : Order p)

def top (i : Fin s) := O.q i*(p i).width

theorem top_pos (i : Fin s) : 0<O.top i := Int.mul_pos (O.pos _) (p i).positive

noncomputable def decode (z : Int) : Words p := by
  classical
  exact fun j =>
    unpack (p j.1).base (p j.1).seq ((z/O.q j.1)%(p j.1).width) j.2

theorem legal (z : Int) : Legal (O.decode z) := by
  classical
  intro j
  exact unpack_valid _ _ _ _

theorem seen (z : Int) (i : Fin s) :
    val (O.decode z) i=z/O.q i%(p i).width := by
  classical
  exact unpack_value (p i).base (p i).nd (rem (p i).positive (z/O.q i))

def Written (x : Words p) (u : Int) :=
  ∀ i, Enc (O.q i) (p i).width u (val x i)

variable {O} {x y x' : Words p} {z z' a a' b ε : Int} {i : Fin s}

theorem readback (g : Legal x) (h : ∀ i, z/O.q i%(p i).width=val x i) :
    O.decode z=x := by
  classical
  funext j
  rcases j with ⟨i,j⟩
  have eq : val x i%(p i).width=(z/O.q i%(p i).width)%(p i).width := by rw [h]
  exact unpack_unique (p i).base (p i).seq (x:=block x i)
    (fun j => g ⟨i,j⟩) eq ((p i).all j)

theorem exchange (d : O.decode z=x) (v : Legal x')
    (fixed : ∀ j, j≠i → val x' j=val x j)
    (change : z'=z+O.q i*(val x' i-val x i)) :
    O.decode z'=x' ∧ z'/O.top i=z/O.top i := by
  have e (j : Fin s) : z/O.q j%(p j).width=val x j := by
    rw [←d,O.seen]
  obtain ⟨hit,high,low⟩ := switch (O.pos _) (p i).positive (e i) (val_digit v i) change
  refine ⟨readback v ?_,high⟩
  intro j
  by_cases same : j=i
  · subst j; exact hit
  rw [fixed j same,←e]
  by_cases lt : j<i
  · have eq : z'%O.top j=z%O.top j := by
      rw [←Int.emod_emod_of_dvd z' (show O.top j∣O.q i from O.prior j i lt),
        low,Int.emod_emod_of_dvd _ (show O.top j∣O.q i from O.prior j i lt)]
    exact (split (O.pos j) eq).2
  · rw [upper (O.top_pos i) (O.pos j) (O.prior i j (by omega)) high]

theorem residue (g : O.Written x a) (f : O.Written x' a')
    (d : O.decode (a'+b)=valSum x' y) (l : -10≤ε) (u : ε≤10)
    (target : z=(a+b+ε)%O.N) (i : Fin s) :
    Close (p i).width 12 (val x i + val y i) (z/O.q i) := by
  have hit := (O.seen (a'+b) i).symm
  rw [d,val_add] at hit
  exact cross_block (O.pos _) (p i).positive (O.divides _)
    (g i) (f i) hit l u target

theorem tolerance (g : O.Written x a) (f : O.Written x' a')
    (d : O.decode (a'+b)=valSum x' y) (l : -10≤ε) (u : ε≤10)
    (target : z=(a+b+ε)%O.N) (sx : Bounded x) (sy : Bounded y) :
    ∀ j, Close ((base p).B j) 12 (x j+y j) (O.decode z j) := by
  classical
  rintro ⟨i,j⟩
  have close := residue g f d l u target i
  have e := close.of_mod rfl (Int.emod_emod _ _).symm
  exact nearby (p i).base (x:=block x i) (y:=block y i) (by decide)
    (fun j => sx ⟨i,j⟩) (fun j => sy ⟨i,j⟩) e ((p i).all j)

end Order
end GSH.Ordinary
