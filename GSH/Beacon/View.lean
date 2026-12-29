module

public import GSH.Beacon.Names
public import GSH.Mix.Microscopic

@[expose] public section

/-!
Position predictions are small sets of residues. A pilot carries
only these predictions, never the comparison test indexed by
an address in this set.
-/
set_option autoImplicit false
namespace GSH.Beacon
open Mix Mix.Residues Mix.Addresses Mix.Carry
open scoped Classical
noncomputable section
open Mixed.PacketSpec
variable {A : Type} {p : Param}
open Stages (listed_inj listed_pi)
variable {m : Int} {B n : Nat}

def View (m : Int) (B : Nat) :=
  {r : Int → Prop // Mix.Small r B ∧ ∀ x, r x → 0≤x ∧ x<m}

namespace View
variable (v : View m B)

def sees (x : Int) := v.val (x%m)

theorem listed (m : Int) (B : Nat) : Listed (View m B) := by
  let enc := fun v : View m B => fun x : Fin m.toNat => v.val (x.val:Int)
  apply listed_inj (listed_pi (Listed.fin _) (fun _ => props)) enc
  intro v w eq
  have yes (x : Int) (h : 0≤x ∧ x<m) : v.val x=w.val x := by
    have e := congrFun eq (⟨x.toNat,by omega⟩ : Fin m.toNat)
    simpa only [enc,Int.toNat_of_nonneg h.1] using e
  apply Subtype.ext
  funext x
  exact propext ⟨fun h => (yes _ (v.property.2 _ h)) ▸ h,
    fun h => (yes _ (w.property.2 _ h)).symm ▸ h⟩

def take (hm : 0<m) {w : A → Prop} (hw : Mix.Small w B) (f : A → Int) : View m B :=
  ⟨_,hw.image (fun a => f a%m),by
    rintro x ⟨a,_,rfl⟩
    exact ⟨Int.emod_nonneg _ (Int.ne_of_gt hm),Int.emod_lt_of_pos _ hm⟩⟩

theorem taken (hm : 0<m) {w : A → Prop} (hw : Mix.Small w B) (f : A → Int)
    {a : A} (h : w a) {x : Int} (e : x%m=f a%m) :
    (take hm hw f).sees x :=
  ⟨a,h,e.symm⟩

end View

structure Channel (A : Type) (B n : Nat) where
  X : Spread (A × Fin n) 0
  Y : Spread (View X.order B × Fin n) 0
  cop : Coprime X.order Y.order

namespace Channel
variable (D : Channel A B n)

def order := D.X.order*D.Y.order
abbrev Raw := View D.X.order B
abbrev Mark := D.Raw × Fin n
abbrev Coarse (k : Int) := Spread D.Mark (100*k)

theorem pos : 0<D.order := Int.mul_pos D.X.big D.Y.big
theorem marks : Listed D.Mark := (View.listed _ _).prod (Listed.fin _)

theorem generate (ha : Listed A) (B n : Nat) :
    Generate (@order A B n) := by
  intro p hp
  obtain ⟨x⟩ := makeSpread (ha.prod (Listed.fin n)) (Int.le_refl 0) p hp
  obtain ⟨y⟩ := makeSpread ((View.listed x.code.order B).prod (Listed.fin n))
    (Int.le_refl 0) _ (Int.mul_pos hp x.pos)
  exact ⟨⟨x.code,y.code,(y.cop.symm.part (Int.dvd_mul_left _ _)).symm⟩,
    Int.mul_pos x.pos y.pos,
    x.cop.product (y.cop.symm.part (Int.dvd_mul_right _ _)).symm⟩

theorem after (k : Int) (hp : 0≤k) :
    Generate (fun Z : D.Coarse k => Z.order) := makeSpread D.marks (by omega)

def hitX (d : Int) (a : A) (s : Fin n) :=
  Carry.Close D.X.order d (D.X.addr (a,s)) 0

def hitY (d : Int) (i : D.Mark) :=
  Carry.Close D.Y.order d (D.Y.addr i) 0

theorem exactX {d : Int} {a b : A} {s j : Fin n}
    (x : D.hitX d a s) (y : D.hitX d b j) : a=b ∧ s=j :=
  Prod.mk.inj (Option.some.inj (D.X.injective (i:=some (b,j)) (x.symm.trans y)))

theorem exactY {d : Int} {i j : D.Mark}
    (x : D.hitY d i) (y : D.hitY d j) : i=j :=
  Option.some.inj (D.Y.injective (i:=some j) (x.symm.trans y))

end Channel

end
end GSH.Beacon
