module

public import GSH.Stages.Cases

@[expose] public section

/-!
The contract used at a stage. The designated external digits of preceding
modules have their final radices. The digits of later modules used in the
contract have radices depending only on the number of stages and tolerance.
-/

set_option autoImplicit false
namespace GSH.Stages
open Pack
variable {s k c : Nat} {δ : Int} {E : Fin s → Type}

structure Common (E : Fin s → Type) (δ : Int) (k : Nat) where
  pos : 0 < δ
  cyc : Cyclic.Separated (Alphabet E k) ((s:Int)*δ)

theorem Common.positive (h : Common E δ k) : 0<h.cyc.m := by
  have p := Int.mul_nonneg (Int.natCast_nonneg s) (Int.le_of_lt h.pos)
  have := h.cyc.big
  omega

/-- Public fields carried by the preliminary tag. -/
abbrev Annotation (h : Common E δ k) (D : Type) (c : Nat) :=
  D × Fin c × Bin s × Fin h.cyc.m.toNat × Answer (Alphabet E k)

theorem annotation_listed (h : Common E δ k) {D : Type} (c : Nat)
    (he : ∀ i, Listed (E i)) (hd : Listed D) :
    Listed (Annotation h D c) := by
  have all := alphabet_listed he k
  exact hd.prod ((Listed.fin _).prod ((Listed.fin _).prod
    ((Listed.fin _).prod (all.prod all).opt)))

/-- The local contract, including accessors for the three singled-out
digits. The bin digit may be read simultaneously by all earlier stages. -/
structure Module (h : Common E δ k) (i : Fin s) (D : Type) (c : Nat)
    (d : Domain s δ) (p : Part) where
  lab : p.T → Full E k i
  aux : p.T → D
  copy : p.T → Fin c
  claim : p.T → Answer (Alphabet E k)
  bin : p.T → Bin s
  anchor : p.T → Int
  ext : p.T → d.Point
  common : p.I
  address : p.I
  reserved : p.I
  common_B : p.base.B common=h.cyc.m
  address_B : p.base.B address=Mix.External.base δ p.count
  reserved_B : p.base.B reserved=Mix.External.base δ (bins s)
  L : p.T → Vec p.I → Prop
  R : p.T → Vec p.I → Prop
  read : d.Point → Vec p.I → Answer (Full E k i)
  veto : d.Id → d.Point → Vec p.I → Prop
  lb : ∀ {t x}, L t x → ∀ j, Signed (p.base.B j) (x j)
  rb : ∀ {t y}, R t y → ∀ j, Signed (p.base.B j) (y j)
  common_L : ∀ {t x}, L t x → x common=anchor t
  address_L : ∀ {t x}, L t x → x address=
    Mix.External.addr δ p.count ((p.rank t).val+1 : Int)
  reserved_L : ∀ {t x}, L t x → x reserved=
    Mix.External.addr δ (bins s) ((bin t).val+1 : Int)
  agree : ∀ {t x y}, L t x → R t y →
    (∀ j, Digit (p.base.B j) (x j+y j)) ∧ omits (read (ext t) (valSum x y)) (lab t)
  stable : ∀ {t x x' y}, L t x → L t x' → R t y →
    read (ext t) (valSum x y) = read (ext t) (valSum x' y)
  active : ∀ {t u x y z l}, t ≠ u → L t x → R u y →
    d.book.near δ (d.box.coord l) (d.box.coord (ext u)) →
    (∀ j, Close (p.base.B j) δ (x j+y j) (z j)) →
    read l z = some (lab t,lab u)
  only_right : ∀ {u y z l} {r : d.Id}, R u y →
    d.book.near δ (d.box.coord l) (fun j => d.box.coord (ext u) j+d.book.shift δ (some r) j) →
    (∀ j, Close (p.base.B j) δ (y j) (z j)) → read l z=none
  only_left : ∀ {t x y z l l₀ r}, L t x → ¬veto r l₀ y →
    Reader.displaced d l₀ l r none →
    (∀ j, Close (p.base.B j) δ (x j+y j) (z j)) → read l z=none
  neither : ∀ {r t y z l l₀}, r ≠ t → ¬veto r l₀ y →
    Reader.displaced d l₀ l r (some t) →
    (∀ j, Close (p.base.B j) δ (y j) (z j)) → read l z=none
  exclusions : ∀ l z, Mix.Small (fun r => veto r l z) 69
  cover : ∀ (z : Vec p.I), (∀ j, Digit (p.base.B j) (z j)) →
    ∀ (e : E i) (u : D) (v : Fin c) (r : Bin s) (q : Answer (Alphabet E k))
      (l : d.Point) (w : Int) (js : List p.I), js.length ≤ k →
    ∃ t x y, (lab t).1=e ∧ aux t=u ∧ copy t=v ∧ bin t=r ∧ claim t=q ∧ ext t=l ∧
      h.cyc.left ⟨i,lab t⟩ (anchor t) ∧ h.cyc.right ⟨i,lab t⟩ (w-anchor t) ∧
      omits (Cyclic.read h.cyc w) ⟨i,lab t⟩ ∧
      L t x ∧ R t y ∧ valSum x y=z ∧ ∀ j ∈ js, ∀ x', L t x' → x' j=x j

end GSH.Stages
