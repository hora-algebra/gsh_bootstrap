module

public import GSH.Mixed.Core.Receipt
public import GSH.Mixed.Core.SignedTable
public import GSH.Small

@[expose] public section

/-!
The early packet types of §§19.1–19.3 and 21.3–21.6. They
contain no port control, late count, phase word, cutoff index or
record of another packet of their own type. An ordinal by itself
contains no claim about the letter position of the post to be used.
-/
set_option autoImplicit false
namespace GSH.Mixed.PacketSpec
open GSH.Pay

/-- Limits.R is the minimum recall age, Limits.d the maximum
low lifetime, Limits.k the reserve, Limits.H the high scale. -/
structure Param where
  L : Limits
  B : Nat
  hist : Nat
  single : Nat
  opposite : Nat
  binary : Nat
  ranks : 0<B
  positive : 0<single ∧ 0<opposite ∧ 0<binary

variable (p : Param) (M V : Type)

abbrev Color := Fin (10*p.B*p.B+10)
abbrev Mask := {Z : Color p → Prop // GSH.Small p.B Z}
abbrev Rank := Fin p.B
abbrev Age := Fin p.L.d
def capacity := 10000*p.L.H

/-- Offsets in the three early table moduli, relative to the
current storage or installation point. -/
structure Position where
  single : Fin p.single
  opposite : Fin p.opposite
  binary : Fin p.binary

/-- The bound on lists is intrinsic even at an arbitrary
replacement. Arbitrary values in a payload cannot make the
signed-order table unsatisfiable by filling an entire color set. -/
inductive Finish where
  | high (Z : Mask p) (z : Color p)
  | singleU
  | lowV (Z : Mask p) (v : Color p)

structure Row where
  kind : Finish p
  place : Position p

structure Field where
  row : Row p
  always : Bool

/-- In the long history index 0 denotes the preceding block.
The newly reserved row is kept outside the 100 old slots.
None as the designated cell refers to this reserved row. -/
abbrev Cell := Fin (capacity p) × Fin 100
abbrev Rows := Cell p → Option (Field p)
abbrev Recent := Fin p.hist → Option (Rank p)

structure Replacement where
  rows : Rows p
  dedicated : Option (Row p)
  designated : Option (Cell p)
  recent : Recent p

/-- One ordinal and the associated numerical map at installation.
The permission bit can be false even when a post is mandatory. -/
structure Recall where
  age : Age p
  install : Bool
  b : M → V

structure HAction where
  history : Replacement p
  post : Recall p M V

/-- Orbit when rank is absent, general with positive k=rank+1
otherwise. The freshness and residual lower bounds are separate
checks. A general count ends at the reference, before the hit. -/
structure HName where
  count : Fin (30*p.L.H+1)
  rank : Option (Rank p)

structure VName where
  count : Fin (p.L.d+1)
  rank : Option (Rank p)

structure Response where
  Z : Mask p
  z : Color p
  y : V
  options : Rank p → HName p
  action : HAction p M V

structure Proposal where
  x : Color p
  claim : V
  data : Response p M V

/-- A real installed H has either a high row or a single-U row.
No residual counter is started again from the first counting site.
The V caller supplies the actual remaining action itself. -/
structure Explicit where
  row : Row p
  target : HName p
  action : HAction p M V
  b : M → V

abbrev Install := Recall p M V ⊕ Explicit p M V

/-- None in target denotes a terminal. Such an order ignores
its installation and history fields. -/
structure LowPlan where
  target : Option (VName p)
  history : Replacement p
  request : Option (Install p M V)

/-- Immutable low packet. At recall the prospective y and initial
input subtraction are not used again. The phase of the actual r₀
is read through the post recording, not guessed in this type. -/
structure RightPacket where
  Z : Mask p
  v : Color p
  y : V
  plan : LowPlan p M V

/-- Post cache entries use only the first constructor. The second
constructor is for an explicit H residual issued by a paying V. -/
abbrev Payload := RightPacket p M V ⊕ Explicit p M V

end GSH.Mixed.PacketSpec
