module

public import GSH.Stages.Tower

@[expose] public section

/-!
Relating the physical address digits to the abstract external shifts.
The hypotheses on the left at this point are all unilateral.
-/

set_option autoImplicit false
namespace GSH.Stages.Tower
open Pack
variable {s k c : Nat} {δ : Int} {E : Fin s → Type} {D : Demand s}
    (a : Tower E D δ k c)

/-- Read the indicated earlier address or later bin. -/
def raw (i : Fin s) (z : a.X) (j : Fin s) :=
  if j=i then 0 else block z j (a.slot i j)

def point (i : Fin s) (z : a.X) := (a.Z i).pack (a.raw i z)

def L (t : a.T) (x : a.X) :=
  (a.stage t.1).L t.2 (block x t.1) ∧
    a.h.cyc.left (a.label t) ((a.stage t.1).anchor t.2) ∧
    ∀ j : Pos a.p, j.1 ≠ t.1 → x j=0

def Near (x y z : a.X) :=
  ∀ j, Close ((base a.p).B j) δ (x j+y j) (z j)

variable {a} {t u : a.T} {x y z x' : a.X} {i j : Fin s}

theorem at_slot (g : a.L t x) (i : Fin s) :
    block x t.1 (a.slot i t.1) =
      Mix.External.addr δ ((a.Z i).n t.1) ((a.number i t : Int)+1) := by
  rw [n_value]
  unfold slot number
  split
  · exact (a.stage t.1).address_L g.1
  · exact (a.stage t.1).reserved_L g.1

theorem at_role (g : a.L t x) (i j : Fin s) :
    a.raw i x j = (a.Z i).book.shift δ (a.role i t) j := by
  by_cases h : t.1=i
  · rw [role,ite_eq_left h,Mix.External.Book.blank]
    unfold raw
    split
    · rfl
    · next n => exact g.2.2 _ (show j≠t.1 by rw [h]; exact n)
  · rw [role,ite_eq_right h]
    by_cases eq : t.1=j
    · subst j
      rw [raw,ite_eq_right h,at_slot g]
      simp [Mix.External.Book.shift,Mix.External.Book.digit,Domain.book,ident]
    · have b : a.raw i x j=0 := by
        unfold raw
        split
        · rfl
        · exact g.2.2 _ (Ne.symm eq)
      rw [b]
      simp [Mix.External.Book.shift,Mix.External.Book.digit,Domain.book,ident,eq,
        Mix.External.addr,Mix.External.code]

theorem raw_sum (x y : a.X) (i j : Fin s) :
    a.raw i (valSum x y) j=a.raw i x j+a.raw i y j := by
  by_cases h : j=i <;> simp [raw,h,block,valSum]

theorem point_stable (g : a.L t x) (f : a.L t x') (y : a.X) (i : Fin s) :
    a.point i (valSum x y)=a.point i (valSum x' y) := by
  apply congrArg (a.Z i).pack
  funext j
  rw [raw_sum,raw_sum,at_role g,at_role f]

theorem Near.raw (err : a.Near x y z) (i j : Fin s) :
    Close ((a.Z i).mod j) δ (a.raw i x j + a.raw i y j) (a.raw i z j) := by
  by_cases eq : j=i
  · simp only [Tower.raw,eq,↓reduceIte,Int.zero_add]
    exact Close.refl (Int.le_of_lt a.h.pos)
  · simp only [Tower.raw,eq,↓reduceIte]
    rw [←size]
    exact err ⟨j,a.slot i j⟩

theorem Near.at_active (err : a.Near x y z) (g : a.L t x) (f : a.L u x')
    (i : Fin s) (hi : u.1=i) :
    (a.Z i).book.near δ ((a.Z i).box.coord (a.point i z))
      (fun j => (a.Z i).box.coord (a.point i (valSum x' y)) j +
        (a.Z i).book.shift δ (a.role i t) j) := by
  apply Domain.shifted
  intro j
  have m := err.raw i j
  rw [raw_sum,at_role f,role,ite_eq_left hi,Mix.External.Book.blank,Int.zero_add]
  rw [←at_role g,Int.add_comm]
  exact m

theorem Near.at_passive (err : a.Near x y z) (g : a.L t x) (f : a.L u x')
    (i : Fin s) (hi : u.1≠i) :
    Reader.displaced (a.Z i) (a.point i (valSum x' y)) (a.point i z)
      (a.ident i u) (a.role i t) := by
  let p := fun j => (a.Z i).book.shift δ (a.role i t) j -
    (a.Z i).book.shift δ (some (a.ident i u)) j
  have near (j : Fin s) : Close ((a.Z i).mod j) δ
      (a.raw i (valSum x' y) j+p j) (a.raw i z j) := by
    have m := err.raw i j
    rw [raw_sum,at_role f,role,ite_eq_right hi]
    unfold p
    rw [←at_role g]
    rw [show ∀ a b c : Int, a+b+(c-a)=c+b from fun a b c => by omega]
    exact m
  have v := (a.Z i).shifted _ _ p near
  intro j
  have h := v j
  simp only [p,←Int.add_sub_assoc] at h
  exact h

end GSH.Stages.Tower
