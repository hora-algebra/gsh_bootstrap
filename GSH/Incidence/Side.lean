module

public import GSH.Incidence.Mate

@[expose] public section

/-!
Signed and weak data at one or two actual or projected
opportunities. The raw weak partners in these formulas
are retained regardless of later mate assignments.
-/
set_option autoImplicit false
namespace GSH.Incidence
open Mixed Mixed.PacketSpec
open scoped Classical
noncomputable section

variable {A M V Aux : Type} {T : Avoider.Action A M V}
    {p : Param} {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {b : Nat}
open Geom Beacon
variable {d : Nat} {k j : Kind}
    {r t : Record D M V b Aux} {l z l' z' x y : Int}

def span (x : Option (Gap b)) : Int :=
  match x with
  | some i => i.span.val
  | none => 0

theorem span.bounded (x : Option (Gap b)) : 0≤span x ∧ span x≤b := by
  cases x <;> simp only [span] <;> omega

namespace Record
variable (r t : Record D M V b Aux)

def atU (z : Int) := z-span r.y
def atV (l : Int) := l+span r.x

def column (k : Kind) (l : Int) : Future p :=
  if k.left then Future.place (.lowU r.left.u) l
  else Future.place .singleV (r.atV l)

def row (k : Kind) (z : Int) : Past p :=
  let a := r.right.packet
  if k.right then Past.atEnd (.lowV a.Z a.v) z
  else Past.atEnd .singleU (r.atU z)

def back (k : Kind) (z : Int) : Back p :=
  if k.right then .right z r.right.weak r.right.mask else .single (r.atU z)

def ahead (k : Kind) (l : Int) : Ahead p :=
  if k.left then .left l r.left.weak else .single (r.atV l)

def singleU (l z : Int) : D.Item :=
  ⟨.first l r.left.weak (r.atU z),some r.left.pilot,none⟩

def singleV (l z : Int) : D.Item :=
  ⟨.last z r.right.weak r.right.mask (r.atV l),none,some r.right.pilot⟩

def pair (l z : Int) : D.Item :=
  ⟨.pair l z r.left.weak t.right.weak t.right.mask,some r.left.pilot,some t.right.pilot⟩

def localItem (k : Kind) (l z : Int) : D.Item :=
  if k.left then
    if k.right then r.pair r l z else r.singleU l z
  else r.singleV l z

theorem partners (live : k≠.passive) (l z : Int) :
    (r.localItem k l z).goal.back=r.back k z ∧
    (r.localItem k l z).goal.ahead=r.ahead k l := by
  cases k <;> first | contradiction | exact ⟨rfl,rfl⟩

theorem unlike (u : k.left) (v : j.right) (l z : Int) :
    (r.pair t l z).goal.back=t.back j z ∧
    (r.pair t l z).goal.ahead=r.ahead k l := by
  simp [back,ahead,u,v,pair,Target.back,Target.ahead]

theorem starts (l : Int) (u : k.left) :
    r.column k l=Future.place (.lowU r.left.u) l := by simp [column,u]

theorem ends (z : Int) (v : k.right) :
    r.row k z=Past.atEnd (.lowV r.right.packet.Z r.right.packet.v) z := by
  simp [row,v]

end Record

end
end GSH.Incidence
