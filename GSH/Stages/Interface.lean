module

public import GSH.Report

@[expose] public section

/-!
Tuple interface for §2.6. The input D i sees each earlier public module
including its type of tags, its digit sequence and all its radices.
The priority order of the readers is independent of the physical order
of the modules. No packing or extra guard digits are assumed here.
-/

set_option autoImplicit false
namespace GSH.Stages
open Pack
variable {s : Nat}

/-- Finite public information supplied at a stage. -/
structure Part where
  T : Type
  I : Type
  tags : Listed T
  seq : List I
  nd : seq.Nodup
  all : ∀ i, i ∈ seq
  base : Base I
  count : Nat
  rank : T → Fin count
  inj : ∀ x y, rank x = rank y → x = y

def Part.width (a : Part) := order a.base a.seq

theorem Part.positive (a : Part) : 0 < a.width :=
  order_pos a.base a.seq

abbrev History (i : Fin s) := (j : Fin s) → j < i → Part
abbrev Demand (s : Nat) := (i : Fin s) → History i → Type
abbrev Parts (s : Nat) := Fin s → Part

def past (a : Parts s) (i : Fin s) : History i := fun j _ => a j

abbrev Clones (k : Nat) := Fin (20 + 15*k)
abbrev Full (E : Fin s → Type) (k : Nat) (i : Fin s) := E i × Clones k
abbrev Alphabet (E : Fin s → Type) (k : Nat) := Σ i, Full E k i

abbrev Tag (a : Parts s) := Σ i, (a i).T
abbrev Pos (a : Parts s) := Σ i, (a i).I
abbrev Words (a : Parts s) := Vec (Pos a)

def base (a : Parts s) : Base (Pos a) :=
  ⟨fun j => (a j.1).base.B j.2,fun j => (a j.1).base.pos j.2⟩

def block {a : Parts s} (x : Words a) (i : Fin s) : Vec (a i).I :=
  fun j => x ⟨i,j⟩

/-- A requested copy number is a literal part of the auxiliary data.
Different requests at the same stage therefore have disjoint tag supplies.
Arbitrary global digit requests are returned with fixed left digits. -/
structure Report (E : Fin s → Type) (D : Demand s) (δ : Int) (k c : Nat) where
  part : Parts s
  label : ∀ i, (part i).T → Full E k i
  aux : ∀ i, (part i).T → D i (past part i)
  copy : ∀ i, (part i).T → Fin c
  claim : Tag part → Answer (Alphabet E k)
  read : Words part → Answer (Alphabet E k)
  L : Tag part → Words part → Prop
  R : Tag part → Words part → Prop
  lb : ∀ {t x}, L t x → ∀ j, Signed ((base part).B j) (x j)
  rb : ∀ {t y}, R t y → ∀ j, Signed ((base part).B j) (y j)
  foreign : ∀ {t x}, L t x → ∀ j : Pos part, j.1 ≠ t.1 → x j=0
  agree : ∀ {t x y}, L t x → R t y →
    (∀ j, Digit ((base part).B j) (x j+y j)) ∧
    read (valSum x y) = claim t ∧ omits (claim t) ⟨t.1,label t.1 t.2⟩
  cross : ∀ {t u x y z}, t ≠ u → L t x → R u y →
    (∀ j, Close ((base part).B j) δ (x j+y j) (z j)) →
    read z = some (⟨t.1,label t.1 t.2⟩,⟨u.1,label u.1 u.2⟩)
  cover : ∀ (z : Words part), (∀ j, Digit ((base part).B j) (z j)) →
    ∀ (i : Fin s) (e : E i) (d : D i (past part i)) (v : Fin c)
      (js : List (Pos part)), js.length ≤ k →
    ∃ (t : (part i).T) (x y : Words part),
      (label i t).1=e ∧ aux i t=d ∧ copy i t=v ∧
      L ⟨i,t⟩ x ∧ R ⟨i,t⟩ y ∧ valSum x y=z ∧
      ∀ j ∈ js, ∀ x', L ⟨i,t⟩ x' → x' j=x j

/-- Main existence target. -/
def Goal {E : Fin s → Type} {D : Demand s} (δ : Int) (k c : Nat) :=
  (∀ i, Listed (E i)) → (∀ i h, Listed (D i h)) → 0 < δ →
    Nonempty (Report E D δ k c)

end GSH.Stages
