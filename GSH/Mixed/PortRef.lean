module

public import GSH.Mixed.SpotRead
public import GSH.Incidence.Compare

@[expose] public section

/-!
One nonempty declaration in the actual record alphabet.
Unlike declarations are paired across the full intervening
zero syntax, including words with arbitrarily many passive
frames. Consecutiveness is a consequence of the read gap.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {α M V Aux : Type} {p : Param} {U : GSH.Beacon.Tables p} {s d L b : Nat}
  {D : GSH.Beacon.Ports U s}

abbrev PortData (α M V : Type) (D : GSH.Beacon.Ports U s) (b : Nat) (Aux : Type) (d : Nat) :=
  Basis α M (Record D M V b Aux) d

structure PortRef (α M V : Type) (D : GSH.Beacon.Ports U s) (b : Nat) (Aux : Type) (d : Nat) where
  data : PortData α M V D b Aux d
  input : Nat
  output : Nat

namespace PortRef
variable (a c : PortRef α M V D b Aux d)

def kind := a.data.val.kind
def saved := a.data.val.payload
def left : Int := (a.input:Int)-a.data.val.startTrim.val
def right : Int := (a.output:Int)+a.data.val.endTrim.val

def Known (L : Nat) (t : Incidence.Program α M V D b Aux d) :=
  Spot L t a.input a.output a.data

def Join :=
  joined d a.kind a.saved a.data.val.endTrim a.output
    c.kind c.saved c.data.val.startTrim c.input

def Mate (L : Nat) (t : Incidence.Program α M V D b Aux d) :=
  a.Known L t ∧ c.Known L t ∧ a.output≤c.input ∧ a.Join c

variable {a c} {t : Incidence.Program α M V D b Aux d} {z : PortRef α M V D b Aux d}

theorem Known.long (a0 : a.Known L t) :
    a.input+L≤a.output ∧ a.output≤headAt t ∧ a.kind≠.passive :=

  Spot.portion a0

theorem Known.apart (a0 : a.Known L t) (c0 : c.Known L t) (earlier : a.output<c.output) :
    a.output≤c.input := Spot.prior a0 c0 earlier

theorem Known.same (a0 : a.Known L t) (c0 : c.Known L t) (pos : 0<L)
    (eq : a.output=c.output) : a=c := by
  unfold Known at a0 c0
  rw [eq] at a0
  obtain ⟨x,y⟩ := Spot.sameend a0 c0 pos
  cases a;cases c
  exact PortRef.mk.injEq _ _ _ _ _ _ |>.mpr ⟨y,x,eq⟩

namespace Mate
variable (h : a.Mate c L t)
include h

theorem positions : a.output≤c.input ∧ c.input≤a.output+3*d := by
  have y := mate.cap.mp ((mate.iff h.2.2.1).mpr h.2.2.2)
  have := y.short
  exact ⟨h.2.2.1,by omega⟩

theorem roles : a.kind.left ∧ a.kind.right=false ∧ c.kind.left=false ∧ c.kind.right :=
  ⟨h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1⟩

theorem order (pos : 0<L) : a.output<c.output := by
  have := h.2.1.long
  have := h.positions
  omega

theorem first (large : 3*d<L) (k : z.Known L t)
    (left : a.output<z.output) : c.output≤z.output := by
  apply Nat.le_of_not_gt
  intro early
  have := h.positions
  have := k.apart h.2.1 early
  have := h.1.apart k left
  have := k.long
  omega

theorem unique_right (large : 3*d<L) (k : a.Mate z L t) : c=z :=
  h.2.1.same k.2.1 (by omega)
    (Nat.le_antisymm (h.first large k.2.1 (k.order (by omega)))
      (k.first large h.2.1 (h.order (by omega))))

theorem unique_left (large : 3*d<L) (k : z.Mate c L t) : z=a := by
  have p : 0<L := by omega
  have := k.order p
  have := h.order p
  apply k.1.same h.1 p
  rcases Nat.lt_trichotomy a.output z.output with lt|eq|lt
  · have := h.first large k.1 lt;omega
  · exact eq.symm
  have := k.first large h.1 lt
  omega

theorem separate (k : c.Mate z L t) : False := by
  have a := h.roles.2.2.1
  have b := k.roles.1
  rw [a] at b
  contradiction

end Mate

end PortRef
end
end GSH.Mixed.Cold

